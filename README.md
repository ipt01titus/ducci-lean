# Binäre Ducci-Folgen in Lean

Welche Bitmuster kehren auf einem Ring nach genau 255 Schritten zu ihrem Ausgangszustand zurück? Bei einem Ducci-Schritt wird jedes Bit gleichzeitig durch seine Summe mit dem linken Nachbarn modulo zwei ersetzt. Für einen Ring mit **2 025 Plätzen** gibt es eine einfache Bauanleitung für sämtliche Lösungen. Man wählt 14 Bits frei, ergänzt ein fünfzehntes so, dass die Anzahl der Einsen gerade ist, und wiederholt den Block 135-mal. So entstehen genau **16 384** verschiedene Startmuster. Alle kehren bereits nach 15 Schritten zurück. [Beweis des Beispiels](CyclicDucci.lean#L1146)

## Was bereits bekannt war

- Über den Binärzahlen lässt sich ein Ring aus $n$ Bits als Polynom modulo $X^n-1$ darstellen. Ein Ducci-Schritt entspricht der Multiplikation mit $1+X$. Die Beschreibung periodischer Zustände durch Paritätsbedingungen und die Verwendung von Polynom-ggT für additive zelluläre Automaten sind in der Literatur belegt. [Breuer (2007), Satz 5 und Gleichung (1)](https://math.colgate.edu/~integers/h24/h24.pdf#page=3) · [Martin, Odlyzko und Wolfram (1984), § 4](https://content.wolfram.com/sw-publications/2020/07/algebraic-properties-cellular-automata.pdf#page=21)
- Die besondere Rolle von Ringlängen, die Differenzen zweier Zweierpotenzen sind, ist aus der Untersuchung maximaler Perioden bekannt. Auch der Spezialfall, in dem Ringlänge und Rückkehrzeit beide gleich $2^b-1$ sind, ist beschrieben. In diesem Fall kehren alle Wörter mit gerader Parität zurück. [Glaser und Schöffl (1995), Sätze 7–9](https://www.fq.math.ca/Scanned/33-4/glaser.pdf#page=7) · [Carmona-Pírez u. a., Satz 3.5](https://arxiv.org/html/2407.19898v2#S3.Thmtheorem5)
- Selbst die **20 Zyklen der Länge 12 auf zwölf Bits** und die **1 091 Zyklen der Länge 15 auf fünfzehn Bits** waren bereits für die Körperabbildung $x\mapsto x^2+x$ tabelliert. In einer Normalbasis entspricht das Quadrieren einer zyklischen Verschiebung der Bits. [Wadsanthat und Panraksa (2019), Tabelle 1](https://www.mathstat.dal.ca/FQ/Papers/57-1/wadsanthat12092018.pdf#page=8)

## Was der Lean-Beweis leistet

Für **jede** positive Ringlänge $n$ und jede positive Rückkehrzeit $r=2^b-1$ setzt man $d=\gcd(n,r)$. Lean beweist beide Richtungen der Blockregel. Jedes nach $r$ Schritten zurückkehrende Wort besteht aus Wiederholungen eines $d$-Bit-Blocks mit gerader Parität. Umgekehrt kehrt jeder so gebaute Ring nach $r$ Schritten zurück. Bei 2 025 Plätzen und 255 Schritten ist $d=15$. Die ersten 14 Bits des Blocks bestimmen also das gesamte Wort. [Allgemeiner Blocksatz](CyclicDucci.lean#L782)

Der Schritt von der Zeit zur räumlichen Wiederholung lässt sich am Beispiel sehen. Sei $S$ die zyklische Verschiebung und $D=I+S$ der Ducci-Schritt. In Charakteristik zwei gilt $D^{256}=I+S^{256}$. Aus $D^{255}v=v$ folgt durch einen weiteren Schritt $S^{256}v=Sv$, also $S^{255}v=v$. Weil auch $S^{2025}v=v$ gilt, ist die Verschiebung um 15 Plätze eine Symmetrie des Musters. Der Blocksatz bestimmt zusätzlich, welche dieser Muster tatsächlich zurückkehren.

Zwei weitere Resultate sind über das Beispiel hinaus verwendbar.

- Für festes $r>0$ hängt die Zahl der Rückkehrmuster für **alle** Ringlängen allein von $\gcd(n,r)$ genau dann ab, wenn $r$ eine Differenz zweier Zweierpotenzen ist. Der Beweis verbindet die Raum-Zeit-Symmetrie mit der Periodenklassifikation. [`gcd_only_lag_iff`](CyclicDucci.lean#L1029)
- Für Polynome $a,f$ über einem Körper mit $f\ne0$ hat der Kern der Multiplikation mit $a$ modulo $f$ die Dimension $\deg\gcd(f,a)$. Das Lemma erlaubt es, Rückkehrmuster zu zählen, ohne die einzelnen Bahnen zu verfolgen. [`finrank_ker_update`](CyclicDucci.lean#L76)

## Welche Neuheitsfrage offenbleibt

**Wo ist die Blockregel für beliebiges $n$ und $r=2^b-1$ bereits ausdrücklich formuliert?** Gesucht ist eine Quelle, die alle zurückkehrenden Wörter als Wiederholungen eines geraden Blocks der Länge $\gcd(n,r)$ charakterisiert, auch wenn Ringlänge und Rückkehrzeit verschieden sind.

Im Literaturabgleich dieses Projekts blieb die Priorität dieser genauen Formulierung ungeklärt. Ihre Gültigkeit ist in Lean bewiesen. Hinweise auf frühere Arbeiten sind willkommen, besonders mit Satznummer oder Seitenangabe. Der [Forschungsbericht](Bericht.pdf) beschreibt die Herleitung, die Kontrollrechnungen und die gesichtete Literatur.

## Selbst nachprüfen

Das Projekt entstand mit Unterstützung von Codex. [Elan](https://lean-lang.org/install/) wählt die in `lean-toolchain` festgelegte Lean-Version 4.33.1. Das Lake-Manifest fixiert die Mathlib-Revision auf `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
git clone https://github.com/ipt01titus/ducci-lean.git
cd ducci-lean
lake exe cache get
lake --wfail build
```

Die unabhängige [Python-Kontrolle](kontrolle.py) benötigt nur Python 3 mit seiner Standardbibliothek. Sie zählt unter anderem alle 4 096 Startzustände des Zwölfer-Rings aus und berechnet für das 2 025-Bit-Beispiel die Kerndimension 14 durch binäre Gauß-Elimination.

```sh
python3 kontrolle.py
```

Das Projekt steht unter der [Apache-Lizenz 2.0](LICENSE).
