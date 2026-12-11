import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    let pairs (A : Finset (ZMod 17)) (a b c : ZMod 17) : Finset (Finset (ZMod 17)) :=
      A.powerset.filter fun t =>
        ∃ u v : ZMod 17, u ∈ A ∧ v ∈ A ∧ u ≠ v ∧ t = {u, v} ∧
          a * u * v + b * (u + v) + c = 0
    let good (A : Finset (ZMod 17)) : Prop :=
      ∀ a b c : ZMod 17, b ^ 2 - a * c ≠ 0 → (pairs A a b c).card ≤ 2
    (∃ A : Finset (ZMod 17), A.card = 6 ∧ good A) ∧
      ∀ A : Finset (ZMod 17), good A → A.card ≤ 6
