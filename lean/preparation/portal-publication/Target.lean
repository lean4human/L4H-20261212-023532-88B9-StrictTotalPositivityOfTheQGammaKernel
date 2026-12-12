import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (q : ℝ), 0 < q → q < 1 →
    let qPochhammerInfinity (a : ℝ) : ℝ :=
      tprod (fun k : ℕ => 1 - a * q ^ k)
    let qGamma (z : ℝ) : ℝ :=
      Real.rpow (1 - q) (1 - z) *
        (qPochhammerInfinity q / qPochhammerInfinity (Real.rpow q z))
    ∀ (m : ℕ), 0 < m →
      ∀ (x y : Fin m → ℝ),
        (∀ i, 0 < x i) → (∀ j, 0 < y j) →
        StrictMono x → StrictMono y →
        0 < Matrix.det (Matrix.of (fun i j => qGamma (x i + y j)))
