import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.ReduceModChar
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-!
# Returns of a cyclic Ducci rule over finite fields

On a ring of sites, one update adds each entry to its left neighbour.
`encode_step` identifies this update with multiplication by `1 + X` modulo
`X^n - 1`. Bézout's identity and rank-nullity give `card_tuple_returns`.

* `card_returns_power_gap` evaluates the polynomial gcd by integer gcds at
  widths which are differences of powers of the characteristic.
* `exists_normal_coordinates` makes the step into the finite-field map
  `x ↦ x + x^q` in a normal basis. `quadratic_fixed_2025` applies this to
  the degree-2025 binary field.
* `tuple_return_iff_generator_dvd` tests individual words at any width and lag.
* `gcd_only_lag_iff` and `gcd_only_width_iff` characterize when an arbitrary
  function of the single integer gcd can count all positive-lag returns.
* `spaceTimeEquiv` interchanges space and time in characteristic two.
  `fixed_iff_repeat_classSums` constructs the returning words at power-gap
  lags; `fixed_iff_repeat_zero_sum` is the Mersenne case.
* `card_same_image` counts merging trajectories at arbitrary binary widths.
  `exactCount_moebius` separates least periods by divisor inversion.
* `twelve_exact_periods` and `example_2025` specialize these results.
  `five_returns` shows why a single integer gcd cannot handle every pair.

Breuer, *Ducci sequences in higher dimensions*, Integers 7 (2007), A24, §2,
describes the polynomial representation and the cycle criterion. Martin,
Odlyzko and Wolfram, *Algebraic properties of cellular automata*, Commun.
Math. Phys. 93 (1984), §4, use polynomial gcds to count predecessors.
Glaser and Schöffl, *Ducci-Sequences and Pascal's Triangle* (1995), Thms. 7–9,
classify the maximal-period case. Wadsanthat and Panraksa, *Distribution of
cycle lengths of a quadratic map over finite fields of characteristic 2*
(2019), Table 1, tabulate the degree-12 and degree-15 cycle counts.
-/

namespace CyclicDucci

open Polynomial
open scoped Classical
noncomputable section

variable {K : Type*} [Field K]

/-- Multiplication by the residue class of the rule polynomial. -/
def update (f a : K[X]) : Module.End K (AdjoinRoot f) :=
  LinearMap.mulLeft K (AdjoinRoot.mk f a)

private theorem reduce_mk (f g : K[X]) (h : g ∣ f) (b : K[X]) :
    AdjoinRoot.algHomOfDvd K f g h (AdjoinRoot.mk f b) = AdjoinRoot.mk g b := by
  simp only [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply, AdjoinRoot.algHomOfDvd_root]

private theorem dvd_iff_mem_range (f a b : K[X]) :
    GCDMonoid.gcd f a ∣ b ↔ AdjoinRoot.mk f b ∈ (update f a).range := by
  rw [gcd_dvd_iff_exists]
  constructor
  · rintro ⟨u, v, rfl⟩
    exact ⟨AdjoinRoot.mk f v, by simp [update]⟩
  · rintro ⟨y, hy⟩
    obtain ⟨v, rfl⟩ := AdjoinRoot.mk_surjective y
    change AdjoinRoot.mk f a * AdjoinRoot.mk f v = AdjoinRoot.mk f b at hy
    rw [← map_mul, AdjoinRoot.mk_eq_mk] at hy
    obtain ⟨u, hu⟩ := hy
    exact ⟨-u, v, by linear_combination -hu⟩

/-- The nullity of polynomial multiplication modulo `f` is the degree of the gcd. -/
theorem finrank_ker_update {f : K[X]} (hf : f ≠ 0) (a : K[X]) :
    Module.finrank K (update f a).ker = (GCDMonoid.gcd f a).natDegree := by
  classical
  let g := GCDMonoid.gcd f a
  let q := AdjoinRoot.algHomOfDvd K f g (gcd_dvd_left f a)
  have reduce (b : K[X]) : q (AdjoinRoot.mk f b) = AdjoinRoot.mk g b :=
    reduce_mk f g _ b
  have onto : Function.Surjective q.toLinearMap := by
    intro y
    obtain ⟨b, rfl⟩ := AdjoinRoot.mk_surjective y
    exact ⟨AdjoinRoot.mk f b, reduce b⟩
  have exactness : q.toLinearMap.ker = (update f a).range := by
    ext x
    obtain ⟨b, rfl⟩ := AdjoinRoot.mk_surjective x
    change q (AdjoinRoot.mk f b) = 0 ↔ _
    rw [reduce, AdjoinRoot.mk_eq_zero]
    exact dvd_iff_mem_range f a b
  let : Module.Finite K (AdjoinRoot f) := Module.Finite.of_basis (AdjoinRoot.powerBasis hf).basis
  have hr := q.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, exactness] at hr
  have hg : Module.finrank K (AdjoinRoot g) = g.natDegree := finrank_quotient_span_eq_natDegree
  rw [hg] at hr
  have hm := (update f a).finrank_range_add_finrank_ker
  change Module.finrank K (update f a).ker = g.natDegree
  rw [Nat.add_comm] at hr
  exact Nat.add_left_cancel (hm.trans hr.symm)

/-- Degree of the common divisor, using the same polynomial gcd over every field. -/
def gcdDegree (f a : K[X]) : ℕ := (GCDMonoid.gcd f a).natDegree

/-- The factor that annihilates states whose two time slices agree. -/
def returnPolynomial (a : K[X]) (t r : ℕ) : K[X] := a ^ t * (a ^ r - 1)

/-- Number of states at which two prescribed times agree, including time zero. -/
theorem card_returns {f : K[X]} (hf : f ≠ 0) (a : K[X]) (t r : ℕ) :
    Nat.card {v : AdjoinRoot f // (update f a)^[t+r] v = (update f a)^[t] v} =
      Nat.card K ^ gcdDegree f (returnPolynomial a t r) := by
  let b := a ^ t * (a ^ r - 1)
  let : Module.Finite K (AdjoinRoot f) := Module.Finite.of_basis (AdjoinRoot.powerBasis hf).basis
  have states : Nat.card {v : AdjoinRoot f // (update f a)^[t+r] v = (update f a)^[t] v} =
      Nat.card (update f b).ker := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro v
    change (AdjoinRoot.mk f a * ·)^[t+r] v = (AdjoinRoot.mk f a * ·)^[t] v ↔
      AdjoinRoot.mk f b * v = 0
    simp only [mul_left_iterate_apply, b, map_mul, map_pow, map_sub, map_one, pow_add]
    rw [← sub_eq_zero]
    ring_nf
  rw [states, Module.natCard_eq_pow_finrank (K := K), finrank_ker_update hf]
  rfl

/-- The state polynomial is read modulo (X^n-1), so the coefficient indices wrap. -/
abbrev modulus (K : Type*) [Field K] (n : ℕ) : K[X] := X ^ n - 1

private theorem modulus_monic (n : ℕ) [NeZero n] : (modulus K n).Monic := by
  simpa [modulus] using monic_X_pow_sub_C (1 : K) (NeZero.ne n)

private theorem modulus_degree (n : ℕ) : (modulus K n).natDegree = n := by
  simpa [modulus] using natDegree_X_pow_sub_C (n := n) (r := (1 : K))

private def cyclicBasis (n : ℕ) [NeZero n] : Module.Basis (Fin n) K (AdjoinRoot (modulus K n)) :=
  (AdjoinRoot.powerBasis' (modulus_monic n)).basis.reindex (finCongr (modulus_degree n))

private theorem cyclicBasis_apply (n : ℕ) [NeZero n] (i : Fin n) :
    cyclicBasis (K := K) n i = AdjoinRoot.root (modulus K n) ^ (i : ℕ) := by
  rw [cyclicBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

/-- Encode the `n` entries as the coefficients of one polynomial residue. -/
def encode (n : ℕ) [NeZero n] : (Fin n → K) ≃ₗ[K] AdjoinRoot (modulus K n) :=
  (cyclicBasis n).equivFun.symm

private theorem encode_apply {n : ℕ} [NeZero n] (v : Fin n → K) :
    encode n v = ∑ i, v i • AdjoinRoot.root (modulus K n) ^ (i : ℕ) := by
  simp only [encode, Module.Basis.equivFun_symm_apply, cyclicBasis_apply]

/-- Rotate to the right, with the last coefficient wrapping to position zero. -/
def rotate {n : ℕ} [NeZero n] (v : Fin n → K) (i : Fin n) : K := v (i - 1)

private theorem root_pow_length (K : Type*) [Field K] (n : ℕ) :
    AdjoinRoot.root (modulus K n)^n = 1 := by
  simpa only [modulus, map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero] using
    (AdjoinRoot.mk_self (f := modulus K n))

private theorem root_shift {n : ℕ} [NeZero n] (i : Fin n) :
    AdjoinRoot.root (modulus K n) ^ ((i + 1 : Fin n) : ℕ) =
      AdjoinRoot.root (modulus K n) * AdjoinRoot.root (modulus K n) ^ (i : ℕ) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    have h := root_pow_length K (m+1)
    rw [← pow_succ', Fin.val_add_one]
    split_ifs with hi
    · subst i
      simpa using h.symm
    · rfl

private theorem encode_rotate {n : ℕ} [NeZero n] (v : Fin n → K) :
    encode n (rotate v) = AdjoinRoot.root (modulus K n) * encode n v := by
  rw [encode_apply, encode_apply, Finset.mul_sum]
  let term (j : Fin n) := rotate v j • AdjoinRoot.root (modulus K n) ^ (j : ℕ)
  change ∑ j, term j = _
  rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin n)) term]
  apply Finset.sum_congr rfl
  intro i _
  simp [term, rotate, root_shift]

/-- Add each entry to its left neighbour. On bits, this is their absolute difference. -/
def step {n : ℕ} [NeZero n] (v : Fin n → K) : Fin n → K := v + rotate v

/-- One step on tuples corresponds exactly to multiplication by (1+X). -/
theorem encode_step (n : ℕ) [NeZero n] :
    Function.Semiconj (encode (K := K) n) step (update (modulus K n) (1 + X)) := by
  intro v
  change encode n (v + rotate v) = AdjoinRoot.mk _ (1 + X) * encode n v
  simp only [map_add, encode_rotate, map_one, AdjoinRoot.mk_X, add_mul, one_mul]

open Fin.NatCast in
/-- In a normal basis, one cyclic update is the linearized polynomial
`x ↦ x + x^q` on a degree-`n` extension of the field with `q` elements. -/
theorem exists_normal_coordinates (K L : Type*) [Field K] [Fintype K] [Field L]
    [Algebra K L] [Finite L] (n : ℕ) [NeZero n] (hn : n = Module.finrank K L) :
    ∃ E : (Fin n → K) ≃ₗ[K] L,
      Function.Semiconj E step (fun x : L => x + x ^ Fintype.card K) := by
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic K L
  let idx : Fin n ≃ (L ≃ₐ[K] L) := (finCongr hn).trans
    (Equiv.ofBijective _ (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K L))
  let b := (IsGalois.normalBasis K L).reindex idx.symm
  have indexed (i : Fin n) : b i = IsGalois.normalBasis K L (φ^i.val) := by
    change (IsGalois.normalBasis K L).reindex idx.symm i = _
    rw [Module.Basis.reindex_apply]
    rfl
  have next (i : Fin n) : b (i+1) = φ (b i) := by
    have reduce : ((i+1 : Fin n) : ℕ) = (i.val+1) % n := by
      conv_lhs => rw [← Fin.cast_val_eq_self i, ← Nat.cast_one (R := Fin n), ← Nat.cast_add]
      rfl
    have ho : orderOf φ = n := (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K L).trans hn.symm
    have powred (j : ℕ) : φ^(j % n) = φ^j := by simpa only [ho] using pow_mod_orderOf φ j
    rw [indexed, indexed, IsGalois.normalBasis_apply (φ^((i+1 : Fin n) : ℕ)),
      IsGalois.normalBasis_apply (φ^i.val), reduce, powred, pow_succ']
    rfl
  let E := b.equivFun.symm
  have sumE (v : Fin n → K) : E v = ∑ i, v i • b i := Module.Basis.equivFun_symm_apply ..
  refine ⟨E, fun v => ?_⟩
  change E (v + rotate v) = E v + φ (E v)
  rw [map_add]
  congr 1
  let term (j : Fin n) := rotate v j • b j
  calc
    E (rotate v) = ∑ j, term j := sumE _
    _ = ∑ i : Fin n, v i • φ (b i) := by
      rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin n)) term]
      apply Finset.sum_congr rfl
      intro i _
      simp [term, rotate, next]
    _ = φ (E v) := by simp [sumE, map_sum]

/-- Count actual tuples whose states agree at times `t` and `t+r`. -/
theorem card_tuple_returns (n : ℕ) [NeZero n] (t r : ℕ) :
    Nat.card {v : Fin n → K // step^[t+r] v = step^[t] v} =
      Nat.card K ^ gcdDegree (modulus K n) (returnPolynomial (1 + X) t r) := by
  let e := encode (K := K) n
  have E := encode_step (K := K) n
  have hc := card_returns (K := K) (modulus_monic n).ne_zero (1 + X) t r
  refine Eq.trans ?_ hc
  apply Nat.card_congr
  apply Equiv.subtypeEquiv e.toEquiv
  intro v
  change _ ↔ (update (modulus K n) (1 + X))^[t+r] (encode n v) =
    (update (modulus K n) (1 + X))^[t] (encode n v)
  rw [← E.iterate_right (t+r) v, ← E.iterate_right t v]
  exact e.injective.eq_iff.symm

private theorem gcdDegree_comm (f g : K[X]) : gcdDegree f g = gcdDegree g f := by
  simp only [gcdDegree, gcd_comm f g]

private theorem gcdDegree_zero_of_coprime {a b : K[X]} (h : IsCoprime a b) :
    gcdDegree a b = 0 :=
  natDegree_eq_zero_of_isUnit ((gcd_isUnit_iff a b).mpr h)

private theorem gcdDegree_of_dvd {a b : K[X]} (h : a ∣ b) : gcdDegree a b = a.natDegree :=
  natDegree_eq_of_degree_eq <| degree_eq_degree_of_associated <|
    associated_of_dvd_dvd (gcd_dvd_left a b) (dvd_gcd dvd_rfl h)

/-- Coprime factors split the degree of the gcd into two summands. -/
private theorem gcdDegree_mul_left {a b : K[X]} (hab : IsCoprime a b) {c : K[X]} (hc : c ≠ 0) :
    gcdDegree (a * b) c = gcdDegree a c + gcdDegree b c := by
  let d := GCDMonoid.gcd a c
  let e := GCDMonoid.gcd b c
  have hd : d ∣ a := gcd_dvd_left ..
  have he : e ∣ b := gcd_dvd_left ..
  have hde : IsCoprime d e := IsCoprime.mono hd he hab
  have hassoc : Associated (GCDMonoid.gcd (a * b) c) (d * e) := by
    apply associated_of_dvd_dvd
    · simpa only [gcd_comm c _, d, e] using gcd_mul_dvd_mul_gcd c a b
    · exact dvd_gcd (mul_dvd_mul hd he) (hde.mul_dvd (gcd_dvd_right ..) (gcd_dvd_right ..))
  have dn : d ≠ 0 := fun h => hc ((gcd_eq_zero_iff a c).mp h).2
  have en : e ≠ 0 := fun h => hc ((gcd_eq_zero_iff b c).mp h).2
  exact (natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hassoc)).trans
    (natDegree_mul dn en)

/-- Common periods modulo any candidate divisor are closed under taking the gcd of their exponents. -/
private theorem associated_period_polynomials (a : K[X]) (m r : ℕ) :
    Associated (GCDMonoid.gcd (a^m - 1) (a^r - 1)) (a^(m.gcd r) - 1) := by
  let d := GCDMonoid.gcd (a^m - 1) (a^r - 1)
  have dvd_iff (k : ℕ) : d ∣ a^k - 1 ↔ orderOf (AdjoinRoot.mk d a) ∣ k := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, map_one, sub_eq_zero,
      orderOf_dvd_iff_pow_eq_one]
  apply associated_of_dvd_dvd
  · apply (dvd_iff _).mpr
    exact Nat.dvd_gcd ((dvd_iff m).mp (gcd_dvd_left ..)) ((dvd_iff r).mp (gcd_dvd_right ..))
  · exact dvd_gcd (dvd_pow_sub_one_of_dvd (Nat.gcd_dvd_left ..))
      (dvd_pow_sub_one_of_dvd (Nat.gcd_dvd_right ..))

private theorem gcdDegree_periods (a : K[X]) (m r : ℕ) :
    gcdDegree (a^m - 1) (a^r - 1) = (m.gcd r) * a.natDegree := by
  have hassoc := associated_period_polynomials a m r
  calc
    _ = (a^(m.gcd r) - 1).natDegree := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hassoc)
    _ = _ := by simpa only [← C_1, natDegree_sub_C] using natDegree_pow a (m.gcd r)

private theorem gcdDegree_powers (a : K[X]) (s t : ℕ) :
    gcdDegree (a^s) (a^t) = min s t * a.natDegree := by
  rcases le_total s t with h | h
  · rw [gcdDegree_of_dvd (pow_dvd_pow a h), min_eq_left h, natDegree_pow]
  · rw [gcdDegree_comm, gcdDegree_of_dvd (pow_dvd_pow a h), min_eq_right h, natDegree_pow]

private theorem gcdDegree_cancel_left {a b c : K[X]} (hac : IsCoprime a c) :
    gcdDegree (a * b) c = gcdDegree b c := by
  apply natDegree_eq_of_degree_eq ∘ degree_eq_degree_of_associated
  apply associated_of_dvd_dvd
  · have h := hac.symm.of_isCoprime_of_dvd_left (gcd_dvd_right (a*b) c)
    exact dvd_gcd (h.dvd_of_dvd_mul_left (gcd_dvd_left ..)) (gcd_dvd_right ..)
  · exact dvd_gcd ((gcd_dvd_left b c).trans (dvd_mul_left ..)) (gcd_dvd_right ..)

private theorem coprime_pow_sub {a : K[X]} {n : ℕ} (hn : 0 < n) :
    IsCoprime a (a^n - 1) := IsCoprime.sub_one_right_of_dvd (dvd_pow_self _ hn.ne')

private theorem gap_identity (p a b n : ℕ) [ExpChar K p] (h : p^a + n = p^b) :
    (X : K[X])^(p^a) * (X^n - 1) =
      (1 + X)^(p^a) * ((1 + X)^n - 1) := by
  simp only [mul_sub, mul_one, ← pow_add, h]
  simp only [add_pow_expChar_pow, one_pow, add_sub_add_left_eq_sub]

/-- At lengths `n = p^b - p^a > 0` only integer gcds are needed. The return lag
`r` is positive. Both transient and periodic initial states are counted. -/
theorem card_returns_power_gap (p a b n : ℕ) [ExpChar K p] [NeZero n]
    (h : p^a + n = p^b) (t r : ℕ) (hr : 0 < r) :
    Nat.card {v : Fin n → K // step^[t+r] v = step^[t] v} =
      Nat.card K ^ (min (p^a) t + (n.gcd r - (p^a).gcd r)) := by
  let A : K[X] := 1 + X
  let F := modulus K n
  let B := A^r - 1
  let s := p^a
  have hn := NeZero.pos n
  have hA : A.natDegree = 1 := by simpa [A, add_comm] using natDegree_X_add_C (1 : K)
  have hB : B ≠ 0 := by
    intro hz
    have hd := congrArg natDegree hz
    change (A^r - C 1).natDegree = (0 : K[X]).natDegree at hd
    rw [natDegree_sub_C, natDegree_pow, hA, Nat.mul_one, natDegree_zero] at hd
    exact hr.ne' hd
  have hF : F ≠ 0 := (modulus_monic n).ne_zero
  have hAB : IsCoprime A B := coprime_pow_sub hr
  have hAX : IsCoprime A X := by
    change IsCoprime (1 + X) X
    rw [add_comm]
    exact IsCoprime.add_one_left_of_dvd dvd_rfl
  have hXF : IsCoprime (X^s) F := (coprime_pow_sub (K := K) (a := X) hn).pow_left
  have hId : X^s * F = A^s * (A^n - 1) := gap_identity p a b n h
  have hXs : (X : K[X])^s = A^s - 1 := by simp [A, s, add_pow_expChar_pow]
  have transient : gcdDegree F (A^t) = min s t := by
    calc
      _ = gcdDegree (X^s * F) (A^t) :=
        (gcdDegree_cancel_left (hAX.symm.pow_left.pow_right)).symm
      _ = gcdDegree ((A^n - 1) * A^s) (A^t) := by rw [hId, mul_comm (A^s)]
      _ = gcdDegree (A^s) (A^t) := gcdDegree_cancel_left (coprime_pow_sub hn).symm.pow_right
      _ = _ := by rw [gcdDegree_powers, hA, Nat.mul_one]
  have periodic : (s.gcd r) + gcdDegree F B = n.gcd r := by
    calc
      _ = gcdDegree (X^s) B + gcdDegree F B := by rw [hXs, gcdDegree_periods, hA, Nat.mul_one]
      _ = gcdDegree (X^s * F) B := (gcdDegree_mul_left hXF hB).symm
      _ = gcdDegree (A^n - 1) B := by rw [hId, gcdDegree_cancel_left hAB.pow_left]
      _ = _ := by rw [show B = A^r - 1 from rfl, gcdDegree_periods, hA, Nat.mul_one]
  rw [card_tuple_returns]
  change Nat.card K ^ gcdDegree F (A^t * B) = _
  rw [gcdDegree_comm F, gcdDegree_mul_left hAB.pow_left hF, gcdDegree_comm (A^t),
    gcdDegree_comm B, transient]
  have remainder : gcdDegree F B = n.gcd r - s.gcd r := by omega
  rw [remainder]

/-- A return valid for every tuple can be tested on the unit state in the residue ring. -/
theorem all_return_iff_dvd (n : ℕ) [NeZero n] (t r : ℕ) :
    (∀ v : Fin n → K, step^[t+r] v = step^[t] v) ↔
      modulus K n ∣ (1 + X)^(t+r) - (1 + X)^t := by
  let e := encode (K := K) n
  let u := AdjoinRoot.mk (modulus K n) (1 + X)
  have iter (k : ℕ) (v : Fin n → K) : e (step^[k] v) = u^k * e v := by
    exact ((encode_step (K := K) n).iterate_right k v).trans (mul_left_iterate_apply ..)
  rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, map_pow, sub_eq_zero]
  change _ ↔ u^(t+r) = u^t
  constructor
  · intro h
    obtain ⟨v, hv⟩ := e.surjective 1
    have := congrArg e (h v)
    rwa [iter, iter, hv, mul_one, mul_one] at this
  · intro h v
    exact e.injective (by rw [iter, iter, h])

/-- The converse to the freshman's dream follows from the interior binomial coefficients. -/
private theorem freshman_iff (p k : ℕ) [Fact p.Prime] [CharP K p] (hk : 0 < k) :
    (1 + X : K[X])^k = 1 + X^k ↔ ∃ b : ℕ, k = p^b := by
  constructor
  · intro h
    refine ⟨multiplicity p k, Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat hk ?_⟩
    intro i hi
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi
    have hi0 : i ≠ 0 := by omega
    have hik : i ≠ k := by omega
    have hc := congrArg (fun f : K[X] => f.coeff i) h
    simp only [coeff_one_add_X_pow, coeff_add, coeff_one, coeff_X_pow, if_neg hi0, if_neg hik,
      zero_add] at hc
    exact Nat.modEq_zero_iff_dvd.mpr ((CharP.cast_eq_zero_iff K p _).mp hc)
  · rintro ⟨b, rfl⟩
    simp [add_pow_expChar_pow]

/-- At time `s = p^a` with `s ∣ n`, the ring returns after `n` further steps for
every initial state exactly when `s + n` is a power of the characteristic. -/
theorem all_return_length_iff (p a n : ℕ) [Fact p.Prime] [CharP K p] [NeZero n]
    (hsn : p^a ∣ n) :
    (∀ v : Fin n → K, step^[p^a+n] v = step^[p^a] v) ↔ ∃ b : ℕ, p^a + n = p^b := by
  let s := p^a
  let k := s+n
  let A : K[X] := 1 + X
  let F := modulus K n
  have hn := NeZero.pos n
  have hk : 0 < k := Nat.add_pos_right s hn
  have frob : A^s = 1 + X^s := by simp [A, s, add_pow_expChar_pow]
  have lead : IsMonicOfDegree A 1 := by simpa [A, add_comm] using isMonicOfDegree_X_add_one (1 : K)
  rw [all_return_iff_dvd, ← freshman_iff (K := K) p k hk]
  change F ∣ A^k - A^s ↔ A^k = 1 + X^k
  have identity : A^k - (1 + X^k) = A^k - A^s - X^s * F := by
    rw [frob]
    simp only [F, modulus, k, pow_add]
    ring
  constructor
  · intro h
    let g : K[X] := A^k - (1 + X^k)
    have hFg : F ∣ g := by
      dsimp only [g]
      rw [identity]
      exact dvd_sub h (dvd_mul_left ..)
    have hx : X^s ∣ A^k - 1 := by
      have := dvd_pow_sub_one_of_dvd (r := A) (dvd_add (dvd_refl s) hsn)
      rwa [frob, add_sub_cancel_left] at this
    have hxg : X^s ∣ g := by
      change X^s ∣ A^k - (1 + X^k)
      rw [← sub_sub]
      exact dvd_sub hx (pow_dvd_pow X (Nat.le_add_right s n))
    have hg := ((coprime_pow_sub (K := K) (a := X) hn).pow_left (m := s)).mul_dvd hxg hFg
    have htop : IsMonicOfDegree (A^k) k := by simpa using lead.pow k
    have hrhs : IsMonicOfDegree (1 + X^k : K[X]) k := by
      rw [add_comm]
      exact (isMonicOfDegree_X_pow K k).add_right (by simpa using hk)
    have hsmall : g.natDegree < k := htop.natDegree_sub_lt hk.ne' hrhs
    have hdeg : (X^s * F).natDegree = k := by
      rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (modulus_monic n).ne_zero,
        natDegree_X_pow, modulus_degree]
    have hz : g = 0 := by
      by_contra hne
      exact (not_dvd_of_natDegree_lt hne (hdeg ▸ hsmall)) hg
    exact sub_eq_zero.mp hz
  · intro h
    have hzero : A^k - (1 + X^k) = 0 := sub_eq_zero.mpr h
    rw [hzero] at identity
    rw [sub_eq_zero.mp identity.symm]
    exact dvd_mul_left ..

section SpaceTime
open Fin.NatCast

/-- A rectangular array with the three-dot relation around each corner, with
both indices read cyclically. The first index runs in reversed space. -/
def Diagram (K : Type*) [Field K] (n r : ℕ) [NeZero n] [NeZero r] :=
  {z : Fin n → Fin r → K // ∀ i j, z i (j+1) = z i j + z (i+1) j}

private def initialRow {n r : ℕ} [NeZero n] [NeZero r] (z : Diagram K n r) (i : Fin n) : K :=
  z.val (-i) 0

private theorem read_row {n r : ℕ} [NeZero n] [NeZero r] (z : Diagram K n r) (k : ℕ) (i : Fin n) :
    (step^[k] (initialRow z)) i = z.val (-i) (k : Fin r) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (step^[k] (initialRow z)) i + (step^[k] (initialRow z)) (i-1) = _
    rw [ih, ih, Nat.cast_succ, z.property]
    congr 2
    abel_nf

/-- Space-time diagrams are in bijection with initial rows fixed by the time lag. -/
def diagramEquiv (n r : ℕ) [NeZero n] [NeZero r] :
    {v : Fin n → K // step^[r] v = v} ≃ Diagram K n r where
  toFun v := ⟨fun i j => (step^[(j : ℕ)] v.val) (-i), by
    intro i j
    have hv : Function.IsPeriodicPt step r v.val := v.property
    have reduce : ((j+1 : Fin r) : ℕ) = (j.val+1) % r := by
      conv_lhs => rw [← Fin.cast_val_eq_self j, ← Nat.cast_one (R := Fin r), ← Nat.cast_add]
      rfl
    dsimp only
    rw [reduce, hv.iterate_mod_apply, Function.iterate_succ_apply']
    change _ + (step^[j.val] v.val) (-i-1) = _ + (step^[j.val] v.val) (-(i+1))
    congr 2
    abel_nf⟩
  invFun z := ⟨initialRow z, by ext i; simp [read_row, initialRow]⟩
  left_inv v := by ext i; simp [initialRow]
  right_inv z := by
    apply Subtype.ext
    funext i j
    simp [read_row]

/-- Transposition exchanges space and time for a binary cyclic difference game. -/
def transposeDiagram [CharP K 2] (n r : ℕ) [NeZero n] [NeZero r] :
    Diagram K n r ≃ Diagram K r n where
  toFun z := ⟨Function.swap z.val, fun i j => by
    change z.val (j+1) i = z.val j i + z.val j (i+1)
    rw [z.property, CharTwo.add_cancel_left]⟩
  invFun z := ⟨Function.swap z.val, fun i j => by
    change z.val (j+1) i = z.val j i + z.val j (i+1)
    rw [z.property, CharTwo.add_cancel_left]⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Fixed states on `n` sites with lag `r` correspond to fixed states on `r` sites with lag `n`. -/
def spaceTimeEquiv [CharP K 2] (n r : ℕ) [NeZero n] [NeZero r] :
    {v : Fin n → K // step^[r] v = v} ≃ {w : Fin r → K // step^[n] w = w} :=
  (diagramEquiv n r).trans ((transposeDiagram n r).trans (diagramEquiv r n).symm)

end SpaceTime

/-- For any spatial width, a time lag which is a difference of powers of two
gives a count in ordinary integer arithmetic. -/
theorem card_fixed_power_gap_lag [CharP K 2] (n r a b : ℕ) [NeZero n] [NeZero r]
    (h : 2^a + r = 2^b) :
    Nat.card {v : Fin n → K // step^[r] v = v} =
      Nat.card K ^ (r.gcd n - (2^a).gcd n) :=
  (Nat.card_congr (spaceTimeEquiv (K := K) n r)).trans <| by
    simpa using card_returns_power_gap (K := K) 2 a b r h 0 n (NeZero.pos n)

/-- In odd characteristic the correction at the root -1 depends on the parity
of the ring size. The third gcd records that correction without a case split. -/
theorem card_fixed_odd_power_gap_lag (p n r a b : ℕ) [ExpChar K p] [NeZero (2 : K)] [NeZero n]
    (hr : 0 < r) (hgap : p^a + r = p^b) :
    Nat.card {v : Fin n → K // step^[r] v = v} =
      Nat.card K ^ (n.gcd r + n.gcd (p^a) - n.gcd (2*p^a)) := by
  let s := p^a
  let F := modulus K n
  let A : K[X] := 1+X
  let B := A^r-1
  have hf : F ≠ 0 := (modulus_monic n).ne_zero
  have hs : A^s = 1 + X^s := by simp [A, s, add_pow_expChar_pow]
  have rel (k : ℕ) : gcdDegree ((X : K[X])^k-1) F = n.gcd k := by
    simpa [F, modulus, Nat.gcd_comm n k] using gcdDegree_periods (X : K[X]) k n
  have hx : IsCoprime ((X : K[X])^s) F := (coprime_pow_sub (NeZero.pos n)).pow_left
  have both : gcdDegree (A^s) F + gcdDegree B F = n.gcd r := by
    rw [← gcdDegree_mul_left (coprime_pow_sub hr).pow_left hf,
      ← gap_identity p a b r hgap, gcdDegree_cancel_left hx, rel]
  have hunit : (2 : K) ≠ 0 := NeZero.ne _
  have inverse : C (2 : K)⁻¹ * (2 : K[X]) = 1 := by
    rw [← map_ofNat C 2, ← map_mul, inv_mul_cancel₀ hunit, map_one]
  have hc : IsCoprime (A^s) ((X : K[X])^s - 1) := by
    refine ⟨C (2 : K)⁻¹, -C (2 : K)⁻¹, ?_⟩
    rw [hs]
    linear_combination inverse
  have twice : A^s * ((X : K[X])^s-1) = X^(2*s)-1 := by
    rw [hs, two_mul, pow_add]
    ring
  have correction : gcdDegree (A^s) F + n.gcd s = n.gcd (2*s) := by
    rw [← rel s, ← gcdDegree_mul_left hc hf, twice, rel]
  have answer : gcdDegree F B = n.gcd r + n.gcd s - n.gcd (2*s) := by
    rw [gcdDegree_comm]
    omega
  simpa only [zero_add, Function.iterate_zero_apply, returnPolynomial, pow_zero,
    one_mul, answer, F, B, A, s] using card_tuple_returns (K := K) n 0 r

section Blocks
open Fin.NatCast

/-- Fill a larger ring by repeating a block from its coordinate zero. -/
def repeatBlock {d : ℕ} [NeZero d] (n : ℕ) (w : Fin d → K) (i : Fin n) : K := w (i.val : Fin d)

private theorem mod_index_add_one {n d : ℕ} [NeZero n] [NeZero d] (hd : d ∣ n) (i : Fin n) :
    (((i+1 : Fin n).val : ℕ) : Fin d) = (i.val : Fin d) + 1 := by
  apply Fin.ext
  have hn : (i+1 : Fin n).val = (i.val+1) % n := by
    conv_lhs => rw [← Fin.cast_val_eq_self i, ← Nat.cast_one (R := Fin n), ← Nat.cast_add]
    rfl
  rw [← Nat.cast_one (R := Fin d), ← Nat.cast_add, Fin.val_natCast, Fin.val_natCast, hn,
    Nat.mod_mod_of_dvd _ hd]

omit [Field K] in
private theorem repeat_injective {n d : ℕ} [NeZero n] [NeZero d] (hd : d ∣ n) :
    Function.Injective (repeatBlock (K := K) (d := d) n) := by
  intro u v huv
  funext j
  let i : Fin n := j.castLE (Nat.le_of_dvd (NeZero.pos n) hd)
  simpa [repeatBlock, i] using congrFun huv i

private theorem repeat_step {n d : ℕ} [NeZero n] [NeZero d] (hd : d ∣ n) :
    Function.Semiconj (repeatBlock (K := K) (d := d) n) step step := by
  intro v
  funext i
  have cast_pred : (((i-1 : Fin n).val : ℕ) : Fin d) = (i.val : Fin d) - 1 := by
    apply eq_sub_iff_add_eq.mpr
    simpa using (mod_index_add_one hd (i-1)).symm
  simp [step, repeatBlock, rotate, cast_pred]

omit [Field K] in
private theorem rotate_iterate {n : ℕ} [NeZero n] (v : Fin n → K) (k : ℕ) (i : Fin n) :
    rotate^[k] v i = v (i - (k : Fin n)) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change rotate^[k] v (i-1) = _
    rw [ih, Nat.cast_succ]
    congr 1
    abel_nf

omit [Field K] in
private theorem rotate_period_self {n : ℕ} [NeZero n] (v : Fin n → K) :
    Function.IsPeriodicPt rotate n v := by
  ext i
  simp [rotate_iterate]

omit [Field K] in
private theorem eq_repeat_of_period {n d : ℕ} [NeZero n] [NeZero d] (v : Fin n → K)
    (h : Function.IsPeriodicPt rotate d v) :
    ∃ w : Fin d → K, repeatBlock n w = v := by
  refine ⟨fun j => v (j.val : Fin n), ?_⟩
  funext i
  -- Apply the same shift to a coordinate so the reduced exponent picks the block entry.
  have he := congrFun (h.iterate_mod_apply i.val) (i + ((i.val % d : ℕ) : Fin n))
  simp only [rotate_iterate, Fin.cast_val_eq_self, add_sub_cancel_right,
    add_sub_cancel_left] at he
  exact he.symm

private theorem iterate_encoded_rotate {n : ℕ} [NeZero n] (k : ℕ) (v : Fin n → K) :
    encode n (rotate^[k] v) = AdjoinRoot.root (modulus K n)^k * encode n v := by
  have h : Function.Semiconj (encode (K := K) n) rotate (AdjoinRoot.root (modulus K n) * ·) :=
    encode_rotate
  exact (h.iterate_right k v).trans (mul_left_iterate_apply ..)

private theorem iter_encode_step {n : ℕ} [NeZero n] (k : ℕ) (v : Fin n → K) :
    encode n (step^[k] v) = (1 + AdjoinRoot.root (modulus K n))^k * encode n v := by
  have H : encode n (step^[k] v) =
      (AdjoinRoot.mk (modulus K n) (1 + X))^k * encode n v :=
    ((encode_step (K := K) n).iterate_right k v).trans (mul_left_iterate_apply ..)
  simpa only [map_add, map_one, AdjoinRoot.mk_X] using H

private theorem spatial_period_gap [CharP K 2] {n r a b : ℕ} [NeZero n]
    (hgap : 2^a+r = 2^b) {v : Fin n → K} (hv : step^[r] v = v) :
    Function.IsPeriodicPt rotate r v := by
  let f := modulus K n
  let x := AdjoinRoot.root f
  let z := encode n v
  have hr : (1+x)^r * z = z := (iter_encode_step r v).symm.trans (congrArg (encode n) hv)
  have he := congrArg (AdjoinRoot.mk f) (gap_identity (K := K) 2 a b r hgap)
  simp only [map_mul, map_pow, map_sub, map_add, map_one, AdjoinRoot.mk_X] at he
  have hzero : (1+x)^r * z - z = 0 := sub_eq_zero.mpr hr
  have hz : x^(2^a) * ((x^r - 1) * z) = 0 := by
    calc
      _ = ((1+x)^(2^a) * ((1+x)^r - 1)) * z := by rw [← mul_assoc]; exact congrArg (· * z) he
      _ = 0 := by rw [mul_assoc, sub_mul, one_mul, hzero, mul_zero]
  have hunit : IsUnit x := (isUnit_pow_iff (NeZero.ne n)).mp
    ((root_pow_length K n).symm ▸ isUnit_one)
  have hcancel := (hunit.pow (2^a)).mul_right_inj.mp (hz.trans (mul_zero _).symm)
  apply (encode n).injective
  rw [iterate_encoded_rotate]
  exact sub_eq_zero.mp (by simpa only [sub_mul, one_mul] using hcancel)

/-- The polynomial with one coefficient per site, beginning at site zero. -/
def wordPolynomial {d : ℕ} (w : Fin d → K) : K[X] := ∑ i, C (w i) * X^i.val

private theorem mk_word {d : ℕ} [NeZero d] (w : Fin d → K) :
    AdjoinRoot.mk (modulus K d) (wordPolynomial w) = encode d w := by
  simp [wordPolynomial, encode_apply, Algebra.smul_def, AdjoinRoot.algebraMap_eq]

/-- Sum of the entries at each residue class of indices modulo `e`. -/
def classSums {d : ℕ} (e : ℕ) [NeZero e] (w : Fin d → K) (j : Fin e) : K :=
  ∑ i : Fin d, if (i.val : Fin e) = j then w i else 0

/-- For arbitrary widths, lags and elapsed times, the returning words are
precisely the multiples of an explicit generator polynomial. -/
theorem tuple_return_iff_generator_dvd {n : ℕ} [NeZero n] (t r : ℕ) (v : Fin n → K) :
    let F := modulus K n
    let B := returnPolynomial (1+X : K[X]) t r
    step^[t+r] v = step^[t] v ↔ (F / GCDMonoid.gcd F B) ∣ wordPolynomial v := by
  let F := modulus K n
  let B := returnPolynomial (1+X : K[X]) t r
  let g := GCDMonoid.gcd F B
  have hg : g ≠ 0 := gcd_ne_zero_of_left (modulus_monic n).ne_zero
  have hf : g * (F/g) = F := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left ..)
  have hb : g * (B/g) = B := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right ..)
  have hc : IsCoprime (F/g) (B/g) := isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hg
  change _ ↔ F/g ∣ wordPolynomial v
  calc
    _ ↔ AdjoinRoot.mk F (B * wordPolynomial v) = 0 := by
      rw [← (encode n).injective.eq_iff, iter_encode_step, iter_encode_step,
        map_mul, mk_word]
      simp only [B, returnPolynomial, map_mul, map_pow, map_sub, map_one, map_add,
        AdjoinRoot.mk_X, pow_add, F]
      rw [← sub_eq_zero]
      constructor <;> intro H <;> linear_combination H
    _ ↔ F ∣ B * wordPolynomial v := AdjoinRoot.mk_eq_zero
    _ ↔ F/g ∣ (B/g) * wordPolynomial v := by
      symm
      rw [← mul_dvd_mul_iff_left hg, hf, ← mul_assoc, hb]
    _ ↔ F/g ∣ wordPolynomial v :=
      ⟨hc.dvd_of_dvd_mul_left, fun H => dvd_mul_of_dvd_right H _⟩

private theorem reduce_word {d e : ℕ} [NeZero e] (w : Fin d → K) :
    AdjoinRoot.mk (modulus K e) (wordPolynomial w) = encode e (classSums e w) := by
  let x := AdjoinRoot.root (modulus K e)
  have hx : x^e = 1 := root_pow_length K e
  have hperiod (k : ℕ) : x^(k % e) = x^k := by
    conv_rhs => rw [← Nat.mod_add_div k e, pow_add, pow_mul, hx, one_pow, mul_one]
  rw [encode_apply]
  simp only [wordPolynomial, map_sum, map_mul, map_pow, AdjoinRoot.mk_X]
  simp only [classSums, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (i.val : Fin e)]
  · simp only [if_true, Fin.val_natCast, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
    change _ = _ * x^(i.val % e)
    rw [hperiod]
    rfl
  · intro j _ hj
    simp [hj.symm]
  · simp

private theorem classSums_iff_dvd {d e : ℕ} [NeZero e] (w : Fin d → K) :
    classSums e w = 0 ↔ modulus K e ∣ wordPolynomial w := by
  rw [← AdjoinRoot.mk_eq_zero, reduce_word, EmbeddingLike.map_eq_zero_iff]

private theorem preimage_iterate_iff [CharP K 2] {d : ℕ} [NeZero d] (a : ℕ) (w : Fin d → K) :
    (∃ u, step^[2^a] u = w) ↔ modulus K (d.gcd (2^a)) ∣ wordPolynomial w := by
  let f := modulus K d
  let A : K[X] := (1+X)^(2^a)
  have hfrob : A = X^(2^a)-1 := by simp [A, add_pow_expChar_pow, CharTwo.sub_eq_add, add_comm]
  have hg : Associated (GCDMonoid.gcd f A) (modulus K (d.gcd (2^a))) := by
    rw [hfrob]
    exact associated_period_polynomials X d (2^a)
  rw [← hg.dvd_iff_dvd_left, dvd_iff_mem_range, mk_word]
  have H (u : Fin d → K) : update f A (encode d u) = encode d (step^[2^a] u) := by
    change AdjoinRoot.mk f A * encode d u = _
    rw [iter_encode_step]
    simp [A, f]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨encode d u, H u⟩
  · rintro ⟨y, hy⟩
    obtain ⟨u, rfl⟩ := (encode (K := K) d).surjective y
    exact ⟨u, (encode d).injective ((H u).symm.trans hy)⟩

private theorem fixed_block_iff_classSums [CharP K 2] {r d a b e : ℕ} [NeZero d] [NeZero e]
    (hr : 0 < r) (hgap : 2^a + r = 2^b) (hdr : d ∣ r) (he : e = d.gcd (2^a))
    (w : Fin d → K) : step^[r] w = w ↔ classSums e w = 0 := by
  rw [classSums_iff_dvd, he, ← preimage_iterate_iff]
  have hab : a < b := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have hsr : 2^a ∣ r := (Nat.dvd_add_right (dvd_refl (2^a))).mp
    (hgap ▸ pow_dvd_pow 2 hab.le)
  constructor
  · intro h
    refine ⟨step^[r-2^a] w, ?_⟩
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le (Nat.le_of_dvd hr hsr), h]
  · rintro ⟨u, rfl⟩
    have H : ∀ v : Fin d → K, step^[2^a+r] v = step^[2^a] v := by
      apply (all_return_iff_dvd d (2^a) r).mpr
      rw [pow_add, ← mul_sub_one, ← gap_identity 2 a b r hgap]
      exact dvd_mul_of_dvd_right (dvd_pow_sub_one_of_dvd hdr) _
    rw [← Function.iterate_add_apply, Nat.add_comm, H]

/-- At lag `r = 2^b - 2^a > 0`, all returning words consist of repeated blocks of
length `d = gcd n r`. Within one block each of the `gcd d (2^a)` residue classes
has zero sum. Every such block gives a returning word. -/
theorem fixed_iff_repeat_classSums [CharP K 2] {n r a b d e : ℕ}
    [NeZero n] [NeZero d] [NeZero e] (hr : 0 < r) (hgap : 2^a + r = 2^b)
    (hd : d = n.gcd r) (he : e = d.gcd (2^a)) (v : Fin n → K) :
    step^[r] v = v ↔ ∃ w : Fin d → K, classSums e w = 0 ∧ repeatBlock n w = v := by
  have hdn : d ∣ n := hd ▸ Nat.gcd_dvd_left ..
  have hdr : d ∣ r := hd ▸ Nat.gcd_dvd_right ..
  have semi := (repeat_step (K := K) hdn).iterate_right r
  constructor
  · intro h
    have rot := (rotate_period_self v).gcd (spatial_period_gap hgap h)
    obtain ⟨w, hw⟩ := eq_repeat_of_period v (hd ▸ rot)
    refine ⟨w, (fixed_block_iff_classSums hr hgap hdr he w).mp ?_, hw⟩
    apply repeat_injective hdn
    rw [semi w, hw, h]
  · rintro ⟨w, hw, rfl⟩
    rw [← semi w, (fixed_block_iff_classSums hr hgap hdr he w).mpr hw]

/-- For the cyclic Ducci rule (Rule 60) in characteristic two, a word returns after
`r = 2^b - 1 > 0` steps iff it repeats a zero-sum block of length `gcd n r`.
Over `ZMod 2` this says one block has even parity. The least period can divide `r` properly.
See Brown–Merzel (2007), Lemma 1 and equations (2)–(3), for the recurrence, and
Kim et al. (arXiv:1905.10579), Lemma 9(2), for the finite-field trace criterion. -/
theorem fixed_iff_repeat_zero_sum [CharP K 2] {n r b d : ℕ} [NeZero n] [NeZero d]
    (hr : 0 < r) (hgap : r+1 = 2^b) (hd : d = n.gcd r) (v : Fin n → K) :
    step^[r] v = v ↔ ∃ w : Fin d → K, (∑ i, w i) = 0 ∧ repeatBlock n w = v := by
  have H := fixed_iff_repeat_classSums (a := 0) (e := 1) hr
    (by simpa [Nat.add_comm] using hgap) hd (by simp) v
  have allSums (w : Fin d → K) : classSums 1 w = 0 ↔ (∑ i, w i) = 0 := by
    simp [funext_iff, classSums]
  simpa only [allSums] using H

/-- For every divisor of a power-gap lag, the returning states on the large ring
are in bijection with those on the gcd-sized ring, by repeating the block. -/
def repeatFixedEquiv [CharP K 2] {n r a b d k : ℕ} [NeZero n] [NeZero d]
    (hgap : 2^a + r = 2^b) (hd : d = n.gcd r) (hk : k ∣ r) :
    {w : Fin d → K // step^[k] w = w} ≃ {v : Fin n → K // step^[k] v = v} := by
  have hdn : d ∣ n := hd ▸ Nat.gcd_dvd_left ..
  let s := (repeat_step (K := K) hdn).iterate_right k
  let f (w : {w : Fin d → K // step^[k] w = w}) :
      {v : Fin n → K // step^[k] v = v} :=
    ⟨repeatBlock n w.val, by rw [← s w.val, w.property]⟩
  apply Equiv.ofBijective f
  constructor
  · intro w z h
    exact Subtype.ext (repeat_injective hdn (congrArg Subtype.val h))
  · intro v
    have H : Function.IsPeriodicPt step k v.val := v.property
    have rot := (rotate_period_self v.val).gcd (spatial_period_gap hgap (H.trans_dvd hk))
    obtain ⟨w, hw⟩ := eq_repeat_of_period v.val (hd ▸ rot)
    have hkw : step^[k] w = w := by
      apply repeat_injective hdn
      rw [s w, hw, v.property]
    exact ⟨⟨w, hkw⟩, Subtype.ext hw⟩

/-- Repeating a block preserves its least temporal period. -/
theorem minimalPeriod_repeat {n d : ℕ} [NeZero n] [NeZero d] (hd : d ∣ n) (w : Fin d → K) :
    Function.minimalPeriod step (repeatBlock n w) = Function.minimalPeriod step w := by
  apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
  intro k
  change step^[k] (repeatBlock n w) = repeatBlock n w ↔ step^[k] w = w
  rw [← (repeat_step hd).iterate_right k w, (repeat_injective hd).eq_iff]

end Blocks

/-- For an arbitrary width, the transient contribution is the valuation of the
root at one in the modulus, capped by the elapsed time. -/
private theorem binary_transient_degree [CharP K 2] (a m t : ℕ) (hm : Odd m) :
    gcdDegree (modulus K (2^a*m)) ((1+X)^t) = min (2^a) t := by
  let A : K[X] := 1 + X
  let Q : K[X] := ∑ i ∈ Finset.range m, X^i
  have ha : A = X - C (1 : K) := by simp [A, CharTwo.sub_eq_add, add_comm]
  have hQ : Q.eval 1 ≠ 0 := by
    obtain ⟨j, hj⟩ := hm
    simp [Q, eval_finsetSum, hj, Nat.cast_add, Nat.cast_mul, CharTwo.two_eq_zero]
  have hc : IsCoprime Q A := by
    rw [ha]
    exact ((irreducible_X_sub_C (1 : K)).coprime_iff_not_dvd.mpr
      (mt dvd_iff_isRoot.mp hQ)).symm
  have factor : modulus K (2^a*m) = Q^(2^a) * A^(2^a) := by
    rw [← mul_pow, ha, C_1, show Q * (X-1) = X^m-1 from geom_sum_mul X m]
    simp only [sub_pow_expChar_pow, one_pow, ← pow_mul, modulus, Nat.mul_comm m]
  change gcdDegree _ (A^t) = _
  rw [factor, gcdDegree_cancel_left hc.pow_left.pow_right, gcdDegree_powers]
  have hd : A.natDegree = 1 := by rw [ha, natDegree_X_sub_C]
  rw [hd, Nat.mul_one]

/-- At every width the number of sources of a reachable state after `t` steps
is independent of the target. -/
theorem card_same_image [CharP K 2] (n a m t : ℕ) [NeZero n] (hn : n = 2^a*m)
    (hm : Odd m) (v : Fin n → K) :
    Nat.card {u : Fin n → K // step^[t] u = step^[t] v} = Nat.card K ^ min (2^a) t := by
  let f := modulus K n
  let L := update f ((1+X)^t)
  have iter (u : Fin n → K) : encode n (step^[t] u) = L (encode n u) := by
    rw [iter_encode_step]
    change _ = AdjoinRoot.mk f ((1+X)^t) * encode n u
    simp [f]
  have equiv := Equiv.subtypeEquiv (encode (K := K) n).toEquiv
    (p := fun u => step^[t] u = step^[t] v) (q := fun w => L w = L (encode n v))
    (fun u => by rw [← (encode n).injective.eq_iff, iter, iter]; rfl)
  let : Module.Finite K (AdjoinRoot f) := Module.Finite.of_basis
    (AdjoinRoot.powerBasis (modulus_monic n).ne_zero).basis
  have fibers : Nat.card {w // L w = L (encode n v)} = Nat.card L.ker :=
    Nat.card_congr (L.toAddMonoidHom.fiberEquivKer (encode n v))
  rw [Nat.card_congr equiv, fibers, Module.natCard_eq_pow_finrank (K := K),
    finrank_ker_update (modulus_monic n).ne_zero]
  change Nat.card K ^ gcdDegree (modulus K n) ((1+X)^t) = _
  rw [hn, binary_transient_degree a m t hm]

/-- For any width, allowing a transient of `t` multiplies each positive-lag
fixed-point count by exactly the same factor. -/
theorem card_returns_with_transient [CharP K 2] (n a m t r : ℕ) [NeZero n]
    (hn : n = 2^a*m) (hm : Odd m) (hr : 0 < r) :
    Nat.card {v : Fin n → K // step^[t+r] v = step^[t] v} =
      Nat.card K ^ min (2^a) t * Nat.card {v : Fin n → K // step^[r] v = v} := by
  let F := modulus K n
  let A : K[X] := 1+X
  have hc : IsCoprime (A^t) (A^r-1) := (coprime_pow_sub hr).pow_left
  have fixed : Nat.card {v : Fin n → K // step^[r] v = v} =
      Nat.card K ^ gcdDegree F (A^r-1) := by
    simpa [returnPolynomial, F, A] using card_tuple_returns (K := K) n 0 r
  have ht : gcdDegree F (A^t) = min (2^a) t := by
    change gcdDegree (modulus K n) ((1+X)^t) = _
    rw [hn, binary_transient_degree a m t hm]
  rw [card_tuple_returns, fixed, ← pow_add]
  change Nat.card K ^ gcdDegree F (A^t * (A^r-1)) = _
  rw [gcdDegree_comm F, gcdDegree_mul_left hc (modulus_monic n).ne_zero,
    gcdDegree_comm (A^t), gcdDegree_comm (A^r-1), ht]

/-- At time `2^a` the transient factor is obtained from a single integer gcd
without factoring the width into its odd and even parts. -/
theorem card_power_time_returns [CharP K 2] (n a r : ℕ) [NeZero n] (hr : 0 < r) :
    Nat.card {v : Fin n → K // step^[2^a+r] v = step^[2^a] v} =
      Nat.card K ^ n.gcd (2^a) * Nat.card {v : Fin n → K // step^[r] v = v} := by
  let A : K[X] := 1+X
  let F := modulus K n
  let s := 2^a
  have ha : A^s = X^s-1 := by simp [A, s, add_pow_expChar_pow, CharTwo.sub_eq_add, add_comm]
  have deg : gcdDegree (A^s) F = n.gcd s := by
    rw [ha]
    simpa [F, modulus, Nat.gcd_comm n s] using gcdDegree_periods (X : K[X]) s n
  have fixed : Nat.card {v : Fin n → K // step^[r] v = v} =
      Nat.card K ^ gcdDegree F (A^r-1) := by
    simpa [returnPolynomial, F, A] using card_tuple_returns (K := K) n 0 r
  rw [fixed, ← pow_add, card_tuple_returns]
  change Nat.card K ^ gcdDegree F (A^s * (A^r-1)) = _
  rw [gcdDegree_comm F, gcdDegree_mul_left (coprime_pow_sub hr).pow_left (modulus_monic n).ne_zero,
    deg, gcdDegree_comm (A^r-1)]

/-- The fixed-point count on the square alone detects exactly the power gaps.
A width `r` with `2^a ∣ r` reaches the bound `2^(r-2^a)` at lag `r`
precisely when adding `2^a` gives a power of two. -/
theorem square_count_iff_power_gap (r a : ℕ) [NeZero r] (hsr : 2^a ∣ r) :
    Nat.card {v : Fin r → ZMod 2 // step^[r] v = v} = 2^(r-2^a) ↔
      ∃ b : ℕ, 2^a+r = 2^b := by
  constructor
  · intro h
    apply (all_return_length_iff 2 a r hsr (K := ZMod 2)).mp
    have hc := card_power_time_returns (K := ZMod 2) r a r (NeZero.pos r)
    rw [h, Nat.card_zmod, Nat.gcd_eq_right hsr, ← pow_add,
      Nat.add_sub_of_le (Nat.le_of_dvd (NeZero.pos r) hsr)] at hc
    let P (v : Fin r → ZMod 2) := step^[2^a+r] v = step^[2^a] v
    have hh : (Finset.univ.filter P).card = (Finset.univ : Finset (Fin r → ZMod 2)).card := by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, ZMod.card] using hc
    simpa using Finset.card_filter_eq_iff.mp hh
  · rintro ⟨b, hb⟩
    rw [card_fixed_power_gap_lag (K := ZMod 2) r r a b hb, Nat.card_zmod,
      Nat.gcd_self, Nat.gcd_eq_left hsr]

/-- The integer-gcd formula holds at every binary width if and only if the
lag is a power gap, for any proposed dyadic correction dividing that lag. -/
theorem all_width_counts_iff_power_gap (r a : ℕ) [NeZero r] (hsr : 2^a ∣ r) :
    (∀ (n : ℕ) [NeZero n], Nat.card {v : Fin n → ZMod 2 // step^[r] v = v} =
      2^(r.gcd n - (2^a).gcd n)) ↔ ∃ b : ℕ, 2^a+r = 2^b := by
  constructor
  · intro h
    apply (square_count_iff_power_gap r a hsr).mp
    simpa [Nat.gcd_eq_left hsr] using h r
  · rintro ⟨b, hb⟩ n _
    simpa only [Nat.card_zmod] using card_fixed_power_gap_lag (K := ZMod 2) n r a b hb

/-- Exactly the positive Mersenne lags give `2^(gcd(n,r)-1)` fixed states for every width. -/
theorem all_width_counts_iff_mersenne (r : ℕ) [NeZero r] :
    (∀ (n : ℕ) [NeZero n], Nat.card {v : Fin n → ZMod 2 // step^[r] v = v} =
      2^(n.gcd r - 1)) ↔ ∃ b : ℕ, r+1 = 2^b := by
  simpa [Nat.gcd_comm r, Nat.add_comm 1] using all_width_counts_iff_power_gap r 0 (by simp)

/-- Number of binary words fixed at the stated lag. -/
abbrev fixedCount (n r : ℕ) [NeZero n] : ℕ :=
  Nat.card {v : Fin n → ZMod 2 // step^[r] v = v}

/-- For any finite dynamical system, a census depending only on `gcd n r`
is equivalent to every cycle length dividing `n`. This connects the Ducci
counting question to the classical classification of maximal periods. -/
theorem counts_depend_on_gcd_iff {α : Type*} [Fintype α] (f : α → α) (n : ℕ) (hn : 0 < n) :
    (∃ H : ℕ → ℕ, ∀ r > 0, Nat.card {x : α // f^[r] x = x} = H (n.gcd r)) ↔
      ∀ x ∈ Function.periodicPts f, Function.minimalPeriod f x ∣ n := by
  classical
  constructor
  · rintro ⟨H, count⟩ x hx
    let k := Function.minimalPeriod f x
    have hk : 0 < k := Function.minimalPeriod_pos_of_mem_periodicPts hx
    let A (j : ℕ) := Finset.univ.filter (fun v => f^[j] v = v)
    have mem (j : ℕ) (v : α) : v ∈ A j ↔ Function.IsPeriodicPt f j v := by
      simp [A, Function.IsPeriodicPt, Function.IsFixedPt]
    have hc (j : ℕ) (hj : 0 < j) : (A j).card = H (n.gcd j) := by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using count j hj
    have subs : A n ⊆ A (n*k) := fun v hv => (mem _ v).mpr (((mem _ v).mp hv).mul_const k)
    have eq := Finset.eq_of_subset_of_card_le subs <| by
      rw [hc _ (Nat.mul_pos hn hk), hc _ hn, Nat.gcd_self, Nat.gcd_eq_left (dvd_mul_right n k)]
    have hbig := (mem (n*k) x).mpr ((Function.isPeriodicPt_minimalPeriod f x).const_mul n)
    exact ((mem n x).mp (eq ▸ hbig)).minimalPeriod_dvd
  · intro h
    refine ⟨fun d => Nat.card {x : α // f^[d] x = x}, fun r hr => ?_⟩
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro x
    change Function.IsPeriodicPt f r x ↔ Function.IsPeriodicPt f (n.gcd r) x
    constructor
    · intro hx
      exact Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr
        (Nat.dvd_gcd (h x (Function.mk_mem_periodicPts hr hx)) hx.minimalPeriod_dvd)
    · exact fun hx => hx.trans_dvd (Nat.gcd_dvd_right ..)

/-- On a fixed binary ring, all positive-lag counts depend only on the integer
gcd with the width exactly when the width is a difference of powers of two.
The forward implication allows an arbitrary function of that gcd. -/
theorem gcd_only_width_iff (n : ℕ) [NeZero n] :
    (∃ H : ℕ → ℕ, ∀ r > 0, fixedCount n r = H (n.gcd r)) ↔
      ∃ a b : ℕ, 2^a+n = 2^b := by
  constructor
  · rintro ⟨count, hcount⟩
    obtain ⟨a, m, hm, hn⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne n)
    have hsn : 2^a ∣ n := ⟨m, hn⟩
    refine ⟨a, (square_count_iff_power_gap n a hsn).mp ?_⟩
    let f := (step : (Fin n → ZMod 2) → _)
    obtain ⟨i, j, hij, heq⟩ : ∃ i j : ℕ, i < j ∧ f^[i] = f^[j] := by
      obtain ⟨i, j, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => f^[k])
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨i, j, hlt, h⟩
      · exact ⟨j, i, hgt, h.symm⟩
    let L := (j-i)*n
    have hL : 0 < L := Nat.mul_pos (Nat.sub_pos_of_lt hij) (NeZero.pos n)
    have periodic (y : Fin n → ZMod 2) : Function.IsPeriodicPt f (j-i) (f^[i] y) := by
      change f^[j-i] (f^[i] y) = f^[i] y
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le, ← heq]
    have all (v : Fin n → ZMod 2) : step^[i+2^a+L] v = step^[i+2^a] v := by
      change f^[i+2^a+L] v = f^[i+2^a] v
      rw [Nat.add_comm (i+2^a) L, Function.iterate_add_apply, Function.iterate_add_apply f i]
      exact (periodic (f^[2^a] v)).mul_const n
    have eventual := card_returns_with_transient (K := ZMod 2) n a m (i+2^a) L hn hm hL
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv all), Nat.card_fun, Nat.card_fin,
      Nat.card_zmod, min_eq_left (Nat.le_add_left _ _)] at eventual
    have same : fixedCount n L = fixedCount n n := by
      rw [hcount L hL, hcount n (NeZero.pos n), Nat.gcd_self, Nat.gcd_eq_left (dvd_mul_left n (j-i))]
    change 2^n = 2^(2^a) * fixedCount n L at eventual
    change fixedCount n n = _
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^(2^a))
    rw [← same, ← eventual, ← pow_add, Nat.add_sub_of_le (Nat.le_of_dvd (NeZero.pos n) hsn)]
  · rintro ⟨a, b, hab⟩
    have ha : a < b := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by have := NeZero.pos n; omega)
    have hsn : 2^a ∣ n := (Nat.dvd_add_right (dvd_refl _)).mp (hab ▸ pow_dvd_pow 2 ha.le)
    refine ⟨fun d => 2^(d - d.gcd (2^a)), fun r hr => ?_⟩
    have hg : (n.gcd r).gcd (2^a) = (2^a).gcd r := by
      rw [Nat.gcd_comm n r, Nat.gcd_assoc, Nat.gcd_eq_right hsn, Nat.gcd_comm]
    simpa [fixedCount, hg] using card_returns_power_gap (K := ZMod 2) 2 a b n hab 0 r hr

/-- Transposition yields the same classification when a lag is fixed and the width varies. -/
theorem gcd_only_lag_iff (r : ℕ) [NeZero r] :
    (∃ H : ℕ → ℕ, ∀ (n : ℕ) [NeZero n], fixedCount n r = H (n.gcd r)) ↔
      ∃ a b : ℕ, 2^a+r = 2^b := by
  rw [← gcd_only_width_iff r]
  constructor
  · rintro ⟨H, h⟩
    refine ⟨H, fun n hn => ?_⟩
    let : NeZero n := ⟨hn.ne'⟩
    exact (Nat.card_congr (spaceTimeEquiv (K := ZMod 2) r n)).trans (by simpa [Nat.gcd_comm] using h n)
  · rintro ⟨H, h⟩
    refine ⟨H, fun n _ => ?_⟩
    exact (Nat.card_congr (spaceTimeEquiv (K := ZMod 2) n r)).trans (by simpa [Nat.gcd_comm] using h n (NeZero.pos n))

/-- Count starting points with a specified positive least period at time `t`.
An aperiodic point has Mathlib minimal period zero. -/
def exactCount {α : Type*} (f : α → α) (t q : ℕ) : ℕ :=
  Nat.card {v : α // Function.minimalPeriod f (f^[t] v) = q}

/-- Partitioning a return equation by the least period gives a divisor sum. -/
theorem sum_exactCount {α : Type*} [Fintype α] (f : α → α) (t r : ℕ) (hr : 0 < r) :
    ∑ d ∈ r.divisors, exactCount f t d = Nat.card {v : α // f^[t+r] v = f^[t] v} := by
  classical
  let least (v : α) := Function.minimalPeriod f (f^[t] v)
  have cond (v : α) : least v ∈ r.divisors ↔ f^[t+r] v = f^[t] v := by
    rw [Nat.mem_divisors, and_iff_left hr.ne', Nat.add_comm t r, Function.iterate_add_apply]
    exact Function.isPeriodicPt_iff_minimalPeriod_dvd.symm
  have asFilter (P : α → Prop) [DecidablePred P] :
      Nat.card {v // P v} = (Finset.univ.filter P).card := by
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc
    _ = ∑ d ∈ r.divisors, (Finset.univ.filter fun v => least v = d).card :=
      Finset.sum_congr rfl fun _ _ => asFilter _
    _ = (Finset.univ.filter fun v => least v ∈ r.divisors).card :=
      Finset.sum_card_fiberwise_eq_card_filter _ _ _
    _ = _ := by simp only [cond, asFilter]

/-- Möbius inversion recovers counts for the least period from two-time return counts. -/
theorem exactCount_moebius {α : Type*} [Fintype α] (f : α → α) (t r : ℕ) (hr : 0 < r) :
    (exactCount f t r : ℤ) = ∑ d ∈ r.divisorsAntidiagonal, ArithmeticFunction.moebius d.1 *
      (Nat.card {v : α // f^[t+d.2] v = f^[t] v} : ℤ) := by
  have H (k : ℕ) (hk : k > 0) : ∑ d ∈ k.divisors, (exactCount f t d : ℤ) =
      (Nat.card {v : α // f^[t+k] v = f^[t] v} : ℤ) := by
    exact_mod_cast sum_exactCount f t k hk
  simpa only [Int.cast_id] using
    ((ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
      (f := fun d => (exactCount f t d : ℤ))
      (g := fun j => (Nat.card {v : α // f^[t+j] v = f^[t] v} : ℤ))).mp H r hr).symm

section Examples

/-- All two-time return counts on twelve bits. -/
theorem twelve_returns (t r : ℕ) (hr : 0 < r) :
    Nat.card {v : Fin 12 → ZMod 2 // step^[t+r] v = step^[t] v} =
      2 ^ (min 4 t + (Nat.gcd 12 r - Nat.gcd 4 r)) := by
  simpa only [Nat.card_zmod, show 2^2 = 4 by decide] using
    card_returns_power_gap (K := ZMod 2) 2 2 4 12 (by decide) t r hr

/-- The synchronized return is sharp in its starting time on the twelve-site ring. -/
theorem twelve_returns_after_four : (∀ v : Fin 12 → ZMod 2, step^[16] v = step^[4] v) ∧
    ¬ (∀ v : Fin 12 → ZMod 2, step^[15] v = step^[3] v) := by
  constructor
  · exact (all_return_length_iff 2 2 12 (by decide)).mpr ⟨4, rfl⟩
  · intro h
    have hc := twelve_returns 3 12 (by decide)
    have all : Nat.card {v : Fin 12 → ZMod 2 // step^[15] v = step^[3] v} = 4096 := by
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv h), Nat.card_fun, Nat.card_fin, Nat.card_zmod]
      decide
    change Nat.card {v : Fin 12 → ZMod 2 // step^[15] v = step^[3] v} = 2048 at hc
    omega

/-- Number of starting twelve-bit words having each positive least period at
time `t`. Taking consecutive differences gives the exact transient lengths. -/
theorem twelve_exact_periods (t r : ℕ) (hr : 0 < r) :
    exactCount (step : (Fin 12 → ZMod 2) → _) t r = 2 ^ min 4 t *
      (match r with | 1 => 1 | 3 => 3 | 6 => 12 | 12 => 240 | _ => 0) := by
  let f := (step : (Fin 12 → ZMod 2) → _)
  let C := exactCount f t
  let P := 2 ^ min 4 t
  have count (k : ℕ) (hk : k > 0) :
      ∑ d ∈ k.divisors, C d = P * 2^(Nat.gcd 12 k - Nat.gcd 4 k) := by
    rw [sum_exactCount f t k hk, twelve_returns t k hk, pow_add]
  by_cases hd : r ∣ 12
  · have h1 := count 1 (by decide)
    have h2 := count 2 (by decide)
    have h3 := count 3 (by decide)
    have h4 := count 4 (by decide)
    have h6 := count 6 (by decide)
    have h12 := count 12 (by decide)
    have ds : Nat.divisors 12 = {1, 2, 3, 4, 6, 12} := by decide
    norm_num [show Nat.divisors 2 = {1,2} by decide,
      show Nat.divisors 3 = {1,3} by decide,
      show Nat.divisors 4 = {1,2,4} by decide,
      show Nat.divisors 6 = {1,2,3,6} by decide, ds] at h1 h2 h3 h4 h6 h12
    have mem : r ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ) := ds ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩
    change C r = P * _
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with h | h | h | h | h | h <;> subst r <;> simp only [mul_zero, mul_one] <;> omega
  · have empty : IsEmpty {v : Fin 12 → ZMod 2 // Function.minimalPeriod f (f^[t] v) = r} := by
      constructor
      rintro ⟨v, h⟩
      let w := f^[t] v
      have hw : w ∈ Function.periodicPts f :=
        Function.minimalPeriod_pos_iff_mem_periodicPts.mp (h ▸ hr)
      have ret : Function.IsPeriodicPt f 12 (f^[4] w) := by
        change f^[12] (f^[4] w) = _
        rw [← Function.iterate_add_apply]
        exact twelve_returns_after_four.1 w
      have hperiod := ret.minimalPeriod_dvd
      rw [Function.minimalPeriod_apply_iterate hw 4, h] at hperiod
      exact hd hperiod
    have zero : C r = 0 := (Nat.card_eq_zero).mpr (Or.inl empty)
    change C r = P * _
    rw [zero]
    split <;> first | contradiction | norm_num at *

/-- A 2025-bit word returns after 255 steps precisely when a 15-bit block of
even parity fills the ring. There are exactly 16384 such words. -/
theorem example_2025 :
    (∀ v : Fin 2025 → ZMod 2, step^[255] v = v ↔
      ∃ w : Fin 15 → ZMod 2, (∑ i, w i) = 0 ∧ repeatBlock 2025 w = v) ∧
    Nat.card {v : Fin 2025 → ZMod 2 // step^[255] v = v} = 16384 := by
  constructor
  · exact fixed_iff_repeat_zero_sum (b := 8) (by decide) (by decide) (by decide)
  · rw [card_fixed_power_gap_lag (K := ZMod 2) 2025 255 0 8 (by decide), Nat.card_zmod]
    decide

/-- The two return tests select the same words; thus every selected least period divides 15. -/
theorem return_2025_iff_fifteen (v : Fin 2025 → ZMod 2) :
    step^[255] v = v ↔ step^[15] v = v :=
  (example_2025.1 v).trans
    (fixed_iff_repeat_zero_sum (r := 15) (b := 4) (d := 15) (by decide) (by decide)
      (by decide) v).symm

/-- Equal integer gcds can give different fixed-point counts outside the power-gap family. -/
theorem five_returns :
    Nat.card {v : Fin 5 → ZMod 2 // step^[5] v = v} = 1 ∧
    Nat.card {v : Fin 5 → ZMod 2 // step^[15] v = v} = 16 := by
  constructor
  · have hc : IsCoprime ((X : (ZMod 2)[X])^5-1) ((1+X)^5-1) := by
      refine ⟨1+X+X^3, 1+X^2+X^3, ?_⟩
      ring_nf
      reduce_mod_char
    simpa [returnPolynomial, modulus, gcdDegree_zero_of_coprime hc] using
      card_tuple_returns (K := ZMod 2) 5 0 5
  · rw [card_fixed_power_gap_lag (K := ZMod 2) 5 15 0 4 (by decide), Nat.card_zmod]
    decide

/-- Every divisor of 15 has an immediate count of returning states on 2025 sites. -/
theorem divisor_returns_2025 (k : ℕ) (hk : k ∣ 15) :
    Nat.card {v : Fin 2025 → ZMod 2 // step^[k] v = v} = 2^(k-1) := by
  have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hk (by decide)
  rw [← Nat.card_congr (repeatFixedEquiv (K := ZMod 2) (n := 2025) (d := 15) (r := 15)
    (a := 0) (b := 4) (by decide) (by decide) hk)]
  simpa [Nat.gcd_eq_right hk] using
    card_returns_power_gap (K := ZMod 2) 2 0 4 15 (by decide) 0 k hkpos

/-- Least periods inside the 255-step return set. All these points already return after 15 steps. -/
theorem least_periods_2025 :
    let C := exactCount (step : (Fin 2025 → ZMod 2) → _) 0
    C 1 = 1 ∧ C 3 = 3 ∧ C 5 = 15 ∧ C 15 = 16365 := by
  let C := exactCount (step : (Fin 2025 → ZMod 2) → _) 0
  change C 1 = 1 ∧ C 3 = 3 ∧ C 5 = 15 ∧ C 15 = 16365
  have count (k : ℕ) (hk : k ∣ 15) : ∑ d ∈ k.divisors, C d = 2^(k-1) := by
    have H := sum_exactCount (step : (Fin 2025 → ZMod 2) → _) 0 k
      (Nat.pos_of_dvd_of_pos hk (by decide))
    simpa only [zero_add, Function.iterate_zero_apply, divisor_returns_2025 k hk] using H
  have h1 := count 1 (by decide)
  have h3 := count 3 (by decide)
  have h5 := count 5 (by decide)
  have h15 := count 15 (by decide)
  norm_num [show Nat.divisors 3 = {1,3} by decide,
    show Nat.divisors 5 = {1,5} by decide,
    show Nat.divisors 15 = {1,3,5,15} by decide] at h1 h3 h5 h15
  omega

/-- The two adjacent occupied sites used in the worked example. -/
def pair15 (i : Fin 15) : ZMod 2 := if i = 0 ∨ i = 1 then 1 else 0

/-- This explicit 2025-bit word has least temporal period 15. -/
theorem pair_2025_period : Function.minimalPeriod step (repeatBlock 2025 pair15) = 15 := by
  rw [minimalPeriod_repeat (by decide : 15 ∣ 2025)]
  have heven : ∑ i, pair15 i = 0 := by decide
  have hret : Function.IsPeriodicPt step 15 pair15 := by
    apply (fixed_iff_repeat_zero_sum (b := 4) (d := 15) (by decide) (by decide)
      (by decide) pair15).mpr
    exact ⟨pair15, heven, funext fun i => by simp [repeatBlock]⟩
  let k := Function.minimalPeriod step pair15
  have hmem : k ∈ ({1,3,5,15} : Finset ℕ) := by
    rw [← show Nat.divisors 15 = {1,3,5,15} by decide]
    exact Nat.mem_divisors.mpr ⟨hret.minimalPeriod_dvd, by decide⟩
  have fixed : step^[k] pair15 1 = pair15 1 := congrFun (Function.isPeriodicPt_minimalPeriod step pair15) 1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h
  · rw [h] at fixed
    exact False.elim ((by decide : step^[1] pair15 1 ≠ pair15 1) fixed)
  · rw [h] at fixed
    exact False.elim ((by decide : step^[3] pair15 1 ≠ pair15 1) fixed)
  · rw [h] at fixed
    exact False.elim ((by decide : step^[5] pair15 1 ≠ pair15 1) fixed)
  · exact h

/-- The same count for the quadratic map considered by Wadsanthat and Panraksa. -/
theorem quadratic_fixed_2025 (L : Type*) [Field L] [Algebra (ZMod 2) L] [Finite L]
    (hdim : Module.finrank (ZMod 2) L = 2025) :
    Nat.card {x : L // (fun z : L => z^2 + z)^[255] x = x} = 16384 := by
  obtain ⟨E, h⟩ := exists_normal_coordinates (ZMod 2) L 2025 hdim.symm
  have semi : Function.Semiconj E step (fun z : L => z^2 + z) := by
    simpa only [ZMod.card, add_comm] using h
  let e := Equiv.subtypeEquiv E.toEquiv
    (p := fun v => step^[255] v = v) (q := fun x => (fun z : L => z^2 + z)^[255] x = x)
    (fun v => by rw [← E.injective.eq_iff, (semi.iterate_right 255) v]; rfl)
  exact (Nat.card_congr e).symm.trans example_2025.2

end Examples

end
end CyclicDucci
