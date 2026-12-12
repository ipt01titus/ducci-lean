# Binäre Ducci-Folgen in Lean

Welche Bitmuster kehren auf einem Ring nach 255 Schritten zu ihrem Ausgangszustand zurück? Bei einem Ducci-Schritt wird jedes Bit gleichzeitig durch seine Summe mit dem linken Nachbarn modulo zwei ersetzt. Für einen Ring mit **2 025 Plätzen** gibt es eine einfache Bauanleitung für sämtliche Lösungen. Man wählt 14 Bits frei, ergänzt ein fünfzehntes so, dass die Anzahl der Einsen gerade ist, und wiederholt den Block 135-mal. So entstehen genau **16 384** verschiedene Startmuster. Alle kehren bereits nach 15 Schritten zurück. [Beweis des Beispiels](CyclicDucci.lean#L1150)

**English.** For binary Ducci sequences (elementary cellular automaton Rule 60), the fixed points after $r=2^b-1$ steps are precisely the repetitions of an even-parity block of length $\gcd(n,r)$. Import `CyclicDucci` and use `CyclicDucci.fixed_iff_repeat_zero_sum`. [Lake setup and Lean example](#in-einem-lean-projekt-verwenden)

## Was bereits bekannt war

- Über den Binärzahlen lässt sich ein Ring aus $n$ Bits als Polynom modulo $X^n-1$ darstellen. Ein Ducci-Schritt entspricht der Multiplikation mit $1+X$. Die Beschreibung periodischer Zustände durch Paritätsbedingungen und die Verwendung von Polynom-ggT für additive zelluläre Automaten sind in der Literatur belegt. [Breuer (2007), Satz 5 und Gleichung (1)](https://math.colgate.edu/~integers/h24/h24.pdf#page=3) · [Martin, Odlyzko und Wolfram (1984), § 4](https://content.wolfram.com/sw-publications/2020/07/algebraic-properties-cellular-automata.pdf#page=21)
- Die besondere Rolle von Ringlängen, die Differenzen zweier Zweierpotenzen sind, ist aus der Untersuchung maximaler Perioden bekannt. Auch der Spezialfall, in dem Ringlänge und Rückkehrzeit beide gleich $2^b-1$ sind, ist beschrieben. In diesem Fall kehren alle Wörter mit gerader Parität zurück. [Glaser und Schöffl (1995), Sätze 7–9](https://www.fq.math.ca/Scanned/33-4/glaser.pdf#page=7) · [Carmona-Pírez u. a., Satz 3.5](https://arxiv.org/html/2407.19898v2#S3.Thmtheorem5)
- Selbst die **20 Zyklen der Länge 12 auf zwölf Bits** und die **1 091 Zyklen der Länge 15 auf fünfzehn Bits** waren bereits für die Körperabbildung $x\mapsto x^2+x$ tabelliert. In einer Normalbasis entspricht das Quadrieren einer zyklischen Verschiebung der Bits. [Wadsanthat und Panraksa (2019), Tabelle 1](https://www.mathstat.dal.ca/FQ/Papers/57-1/wadsanthat12092018.pdf#page=8)

## Was der Lean-Beweis leistet

Für **jede** positive Ringlänge $n$ und jede positive Rückkehrzeit $r=2^b-1$ setzt man $d=\gcd(n,r)$. Lean beweist beide Richtungen der Blockregel. Jedes nach $r$ Schritten zurückkehrende Wort besteht aus Wiederholungen eines $d$-Bit-Blocks mit gerader Parität. Umgekehrt kehrt jeder so gebaute Ring nach $r$ Schritten zurück. Bei 2 025 Plätzen und 255 Schritten ist $d=15$. Die ersten 14 Bits des Blocks bestimmen also das gesamte Wort. [Allgemeiner Blocksatz](CyclicDucci.lean#L786)

Der Schritt von der Zeit zur räumlichen Wiederholung lässt sich am Beispiel sehen. Sei $S$ die zyklische Verschiebung und $D=I+S$ der Ducci-Schritt. In Charakteristik zwei gilt $D^{256}=I+S^{256}$. Aus $D^{255}v=v$ folgt durch einen weiteren Schritt $S^{256}v=Sv$, also $S^{255}v=v$. Weil auch $S^{2025}v=v$ gilt, ist die Verschiebung um 15 Plätze eine Symmetrie des Musters. Der Blocksatz bestimmt zusätzlich, welche dieser Muster tatsächlich zurückkehren.

Zwei weitere Resultate sind über das Beispiel hinaus verwendbar.

- Für festes $r>0$ hängt die Zahl der Rückkehrmuster für **alle** Ringlängen allein von $\gcd(n,r)$ genau dann ab, wenn $r$ eine Differenz zweier Zweierpotenzen ist. Der Beweis verbindet die Raum-Zeit-Symmetrie mit der Periodenklassifikation. [`gcd_only_lag_iff`](CyclicDucci.lean#L1033)
- Für Polynome $a,f$ über einem Körper mit $f\ne0$ hat der Kern der Multiplikation mit $a$ modulo $f$ die Dimension $\deg\gcd(f,a)$. Das Lemma erlaubt es, Rückkehrmuster zu zählen, ohne die einzelnen Bahnen zu verfolgen. [`finrank_ker_update`](CyclicDucci.lean#L76)

## Literaturbefund zur Blockregel

**In der Ducci-Literatur lässt sich die Regel bereits aus Brown und Merzel (2007) ableiten.** In *The Number of Ducci Sequences with Given Period* beschreibt Lemma 1 auf S. 116 den gemeinsamen ggT-Block zweier räumlicher Perioden. Die Gleichungen (2)–(3) auf S. 117 charakterisieren die Rückkehr nach einer vorgegebenen Schrittzahl. Für $r=2^b-1$ sind alle Binomialkoeffizienten der Zeile $r$ ungerade. Die Rückkehrbedingung lautet dann, dass jedes Fenster aus $r$ aufeinanderfolgenden Bits gerade Parität hat. Vergleicht man zwei benachbarte Fenster, bleibt $v_i=v_{i+r}$. Auf dem Ring der Länge $n$ wiederholt sich also ein Block der Länge $d=\gcd(n,r)$. Weil ein Fenster aus $r/d$ Kopien besteht und $r/d$ ungerade ist, hat es genau dann gerade Parität, wenn ein Block gerade Parität hat. Das liefert beide Richtungen. [Brown und Merzel, *Fibonacci Quarterly* 45 (2007), 115–121, PDF](https://www.fq.math.ca/Papers1/45-2/brown.pdf#page=2)

**Über endlichen Körpern ist die entsprechende Lösungsmenge ausdrücklich beschrieben.** Kim, Choe, Lee, Go und Mesnager setzen $T_k(x)=\sum_{j=0}^{k-1}x^{2^j}$. Für $d=\gcd(n,k)$ und ungerades $k/d$ sind die Nullstellen von $T_k$ in $\mathbb F_{2^n}$ genau die Elemente des Unterkörpers $\mathbb F_{2^d}$ mit absoluter Spur null. Für $k=r=2^b-1$ gilt beim Ducci-Schritt in Normalbasiskoordinaten $f(x)=x^2+x$ die Identität $f^{\circ r}(x)+x=T_r(x)^2$. Der Unterkörper entspricht den wiederholten $d$-Blöcken. Die Spur im Unterkörper ist die Parität eines einzelnen Blocks, selbst wenn der Ring eine gerade Anzahl von Kopien enthält. [Kim u. a., arXiv:1905.10579 (2019), Lemma 9(2), S. 4](https://arxiv.org/pdf/1905.10579#page=4)

Der Beitrag dieses Projekts ist die explizite Blockformulierung mit maschinengeprüftem Beweis. Offen bleibt die **historische Priorität der Formulierung für Bitringe**. In den geprüften Quellen haben wir keine frühere Stelle gefunden, die beliebiges $n$, die Rückkehrzeit $2^b-1$ und den wiederholten geraden ggT-Block zusammen als Ducci-Satz ausspricht. Ein Hinweis mit Satz- oder Seitenangabe würde diese Frage weiter klären. [Forschungsbericht mit Literaturabgleich auf S. 6](Bericht.pdf)

## In einem Lean-Projekt verwenden

Für ein Lake-Projekt mit Lean `v4.33.1` diesen Eintrag zur `lakefile.toml` hinzufügen. `lake update ducci` trägt die aufgelöste Git-Revision ins Manifest ein. Mit `lake exe cache get` lädt man die vorkompilierten Mathlib-Abhängigkeiten, mit `lake build CyclicDucci` baut man die Bibliothek.

```toml
[[require]]
name = "ducci"
git = "https://github.com/ipt01titus/ducci-lean.git"
rev = "v1.0.0"
```

Auf sechs Plätzen kehrt ein Wort nach drei Schritten genau dann zurück, wenn es aus zwei Kopien eines geraden Dreierblocks besteht. So kehrt `110110` zurück. Bei `100100` hat zwar das ganze Wort zwei Einsen, doch sein Dreierblock enthält nur eine. Die folgende Lean-Datei wendet den allgemeinen Satz auf diesen Ring an.

```lean
import CyclicDucci

open CyclicDucci

#check CyclicDucci.fixed_iff_repeat_zero_sum

example (v : Fin 6 → ZMod 2) :
    step^[3] v = v ↔
      ∃ w : Fin 3 → ZMod 2, (∑ i, w i) = 0 ∧ repeatBlock 6 w = v :=
  fixed_iff_repeat_zero_sum (b := 2) (by decide) (by decide) (by decide) v
```

In der Lean-Infoview zeigt `#check` die vollständigen Voraussetzungen. Wer mit einer gegebenen Rückkehr einen Block gewinnen will, verwendet die Richtung `.mp`. Um aus einem Block eine Rückkehr zu beweisen, verwendet man `.mpr`.

**Suche ohne Satznamen.** Wer nach einer Charakterisierung durch einen wiederholten Block sucht, kann die Form der Aussage eingeben. Lean findet so den Paritätssatz und die Verallgemeinerung `fixed_iff_repeat_classSums` für Differenzen zweier Zweierpotenzen.

```lean
import CyclicDucci
import Mathlib.Tactic.Find

#find _ ↔ ∃ w, _ ∧ CyclicDucci.repeatBlock _ w = _
```

## Selbst nachprüfen

[Elan](https://lean-lang.org/install/) wählt die in `lean-toolchain` festgelegte Lean-Version 4.33.1. Das Lake-Manifest fixiert die Mathlib-Revision auf `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
git clone --branch v1.0.0 https://github.com/ipt01titus/ducci-lean.git
cd ducci-lean
lake exe cache get
lake --wfail build
```

Die unabhängige [Python-Kontrolle](kontrolle.py) benötigt nur Python 3 mit seiner Standardbibliothek. Sie zählt unter anderem alle 4 096 Startzustände des Zwölfer-Rings aus und berechnet für das 2 025-Bit-Beispiel die Kerndimension 14 durch binäre Gauß-Elimination.

```sh
python3 kontrolle.py
```

Das Projekt steht unter der [Apache-Lizenz 2.0](LICENSE).

## Zitieren und Mitwirkung

Urs Mueller (2026). *Binary Ducci sequences in Lean: a formal proof of the even-parity block criterion* (Version 1.0.0) [Software]. Zenodo. [https://doi.org/10.5281/zenodo.25131720](https://doi.org/10.5281/zenodo.25131720)

[Zitierdaten](CITATION.cff) · [GitHub-Release](https://github.com/ipt01titus/ducci-lean/releases/tag/v1.0.0)

OpenAI Codex schrieb die Lean-Formalisierung und das Python-Prüfprogramm, recherchierte die Vorarbeiten und wirkte an Bericht und Dokumentation mit. Der Literaturvergleich oben erläutert, welche Aussagen bereits bekannt waren und welche Frage zur historischen Priorität offen ist.
