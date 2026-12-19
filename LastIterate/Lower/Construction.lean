module

public import LastIterate.Lower.Assembly
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The proposed family of histories

All functions are defined before choosing the ordering of the labels. The time argument
`t` is the number of completed steps. The manuscript's remaining-time variable is `r n t`.
The integrals of the compactly supported bump can stop at 3. In the two deterministic
paths, one coordinate represents the common geometric tail of the finitely many vectors.
-/

@[expose] public section

namespace LastIterate.Lower.Construction

open Real Finset Filter

noncomputable section

/-- Numerical constants independent of the horizon. -/
structure Params where
  K : ℝ
  γ : ℝ
  ζ₀ : ℝ
  ζ : ℝ
  σ : ℝ
  η : ℝ
  ρ : ℝ
  ε : ℝ
  ω : ℝ

def pad (n : ℕ) := ⌊(n:ℝ)^((4:ℝ)/5)⌋₊
def N (n : ℕ) := n + pad n
def L (n : ℕ) := log (N n)
def B (n : ℕ) := width (stages n)
def M₀ (n : ℕ) := N n / (stages n)^(100 * stages n)
def M (n : ℕ) := M₀ n / (stages n)^(700 * stages n)
def r (n t : ℕ) : ℝ := (N n:ℝ) - t
def ξ (n t : ℕ) := max (log ((M₀ n:ℝ) / r n t)) 0
def y (n t : ℕ) := max (log ((M n:ℝ) / r n t)) 0

def clip (x : ℝ) := min 1 (max 0 x)
def z (n t : ℕ) := ∑ j ∈ range (5*stages n),
  clip ((ξ n t - stages n * B n / 2 - 2 * j * B n) / B n)
def lam (n t : ℕ) := clip ((ξ n t - 3 * stages n * B n) / (stages n * B n))
def χ (n t : ℕ) := clip ((ξ n t - 5 * stages n * B n) / (stages n * B n))

def wmin (n : ℕ) := (stages n:ℝ)^(2400*stages n)
def wmax (n : ℕ) := (stages n:ℝ)^(2700*stages n)
def floorCoeff (n : ℕ) := ((stages n:ℝ)^(2300*stages n))⁻¹
def Q (w : ℝ) := 1 - 1/w

def slow (p : Params) (n : ℕ) := p.ζ₀ * B n / √(L n)
def fast (p : Params) (n : ℕ) := p.ζ * B n
def amp (p : Params) (n i : ℕ) :=
  1 + (min i (4 * stages n) : ℕ) * slow p n + (i - 4 * stages n : ℕ) * fast p n

def ψ (p : Params) (n t : ℕ) :=
  Ramps.height (amp p n) ⌊z n t⌋₊ (z n t - ⌊z n t⌋₊)

def mainWeight (p : Params) (n t i : ℕ) :=
  amp p n i * max (1 - |z n t - i|) 0

def main (p : Params) (n t j : ℕ) :=
  ∑ i : Fin (5*stages n+1), mainWeight p n t i.val * Q (wmin n * 4^i.val)^j

def slowRecord (p : Params) (n t j : ℕ) :=
  √(p.γ * B n ^ 3 / L n) * Q (wmin n * exp (ξ n t / B n))^j

def weight (n : ℕ) (x : ℝ) := 1 / (1 + (L n - 1) * exp (-x/8))
def drift (n : ℕ) (x : ℝ) := ∫ u in (0:ℝ)..x, weight n u ^ ((1:ℝ)/3)

def lateRecord (p : Params) (n t j : ℕ) :=
  √p.σ * √(p.η * B n ^ 3) * lam n t * Q (wmin n * exp (drift n (y n t) / B n))^j

def count (n : ℕ) := Nat.log 2 (M n) + 1 - Nat.log 2 (pad n)
def freqScale (n : ℕ) (i : Fin (count n)) : ℝ := 2^(Nat.log 2 (pad n) + i.val)
def scaleWeight (n : ℕ) (i : Fin (count n)) := weight n (log (M n / freqScale n i))

def bump (x : ℝ) := max 0 (min 1 (min (2*x-1) (3-x)))
def radial (p : Params) (x : ℝ) := 1 - p.ε * ∫ u in x..3, bump u
def radiusFactor (p : Params) (n t : ℕ) (i : Fin (count n)) :=
  χ n t * radial p (r n t / freqScale n i)
def angle (p : Params) (n t : ℕ) (i : Fin (count n)) :=
  p.ω * r n t / freqScale n i

def weight4 (p : Params) (n t : ℕ) (i : Fin (count n)) (l : Fin 4) : ℝ :=
  √p.σ * √(scaleWeight n i) * Wave.coeff (32 * lam n t)
    (√p.ω * radiusFactor p n t i) (angle p n t i) l

def waveRecord (p : Params) (n : ℕ) (i : Fin (count n)) (t j : ℕ) :=
  ∑ l : Fin 4, weight4 p n t i l * Q (wmin n * 4^l.val)^j

/-- Three base records followed by one four-width mixture per dyadic scale. -/
def signals (p : Params) (n : ℕ) : Fin (count n + 3) → Record.Array2 :=
  Fin.cases (main p n) (Fin.cases (slowRecord p n)
    (Fin.cases (lateRecord p n) (waveRecord p n)))

def decrement (n t : ℕ) :=
  (1 + if r n t ≤ (M₀ n:ℝ) / (stages n:ℝ)^100 then (stages n:ℝ)^4 else 0) / √(N n)
def scalar (n t : ℕ) := 10 * √(N n) - ∑ j ∈ range t, decrement n (j+1)

def dim (n : ℕ) := ⌈L n⌉₊ + 5

/-- The final coordinate encodes all basis indices from `dim n - 1` onwards.
Its tail norm multiplier is `1 / sqrt (1 - (4/5)^2) = 5/3`. -/
def vertex (n i : ℕ) (j : Fin (dim n)) : ℝ :=
  if j.val < i then 0 else if j.val = i then 1 else
    -(1/10) * ((4:ℝ)/5)^(j.val-i-1) * (if j.val + 1 = dim n then 5/3 else 1)

def path (n : ℕ) (x : ℝ) (j : Fin (dim n)) :=
  Ramps.mix (x - ⌊x⌋₊) (vertex n ⌊x⌋₊ j) (vertex n (⌊x⌋₊ + 1) j)

def smoothPath (n : ℕ) (x : ℝ) (j : Fin (dim n)) :=
  ∫ u in (0:ℝ)..1, path n (x+u) j

def earlyClock (p : Params) (n t : ℕ) (j : Fin (dim n)) :=
  let l := min (r n t) (M₀ n)
  √(p.γ / L n) * √l * path n (log l) j

def latePath (p : Params) (n : ℕ) (x : ℝ) (j : Fin (dim n)) :=
  √(p.ρ * x * weight n (log (M n / x))) * smoothPath n (log x) j

def lateClock (p : Params) (n t : ℕ) (j : Fin (dim n)) :=
  √p.σ * latePath p n (min (r n t) (M n)) j

def plane (p : Params) (n t : ℕ) (i : Fin (count n)) (axis : Bool) :=
  √p.σ * √(freqScale n i * scaleWeight n i) * radiusFactor p n t i *
    (if axis then sin (angle p n t i) else cos (angle p n t i))

abbrev Axis (n : ℕ) :=
  Unit ⊕ Fin (dim n) ⊕ Fin (dim n) ⊕ (Fin (count n) × Bool)

def clocks (p : Params) (n t : ℕ) : Axis n → ℝ :=
  Sum.elim (fun _ ↦ scalar n t) (Sum.elim (earlyClock p n t)
    (Sum.elim (lateClock p n t) (fun a ↦ plane p n t a.1 a.2)))

def earlyHeight (p : Params) (n t : ℕ) :=
  ψ p n t + p.γ / L n * (B n^2/4 - p.K) * ξ n t + r n t / N n

def auxHeight (p : Params) (n t : ℕ) :=
  -p.η * B n^3 * lam n t ^ 2 / 4 + p.η * B n^2 * drift n (y n t) / 4

def clockHeight (p : Params) (n t : ℕ) :=
  -(∫ x in min (r n t) (M n)..(M n:ℝ), ∑ j : Fin (dim n),
    (deriv (fun u ↦ latePath p n u j) x)^2)

def waveCharge (p : Params) (n t : ℕ) (i : Fin (count n)) :=
  (128 * √(scaleWeight n i) * lam n t)^2 / 4 +
    p.ε^2 * scaleWeight n i * ∫ u in (r n t / freqScale n i)..3, bump u ^ 2

def base (p : Params) (n t : ℕ) :=
  earlyHeight p n t + p.σ * (auxHeight p n t + clockHeight p n t - ∑ i, waveCharge p n t i)

def data (p : Params) (n : ℕ) : Blocks (count n + 3) (Fintype.card (Axis n)) where
  pad := pad n
  k := 1 / 64 / L n
  τ := floorCoeff n
  q := Q (wmax n)
  signal := signals p n
  clock j t := clocks p n t ((Fintype.equivFin (Axis n)).symm j)
  base := base p n

end

end LastIterate.Lower.Construction
