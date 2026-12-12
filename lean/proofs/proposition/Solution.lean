-- trureturing-ref: e9f306d23b3c52f8cd5108ce0dcfc77de5d68c38
import Target
import D5.S3.Arith.FiniteFields.ProjectiveSidon17

open D5.S3.Arith.FiniteFields.ProjectiveSidon (equation solutionPairs mem_solutionPairs) in
theorem wishpool_solution : wishpool_target_prop := by
  classical
  letI : Fact (Nat.Prime 17) := ⟨by decide⟩
  let pairs (A : Finset (ZMod 17)) (a b c : ZMod 17) : Finset (Finset (ZMod 17)) :=
    A.powerset.filter fun t =>
      ∃ u v : ZMod 17, u ∈ A ∧ v ∈ A ∧ u ≠ v ∧ t = {u, v} ∧
        a * u * v + b * (u + v) + c = 0
  let good (A : Finset (ZMod 17)) : Prop :=
    ∀ a b c : ZMod 17, b ^ 2 - a * c ≠ 0 → (pairs A a b c).card ≤ 2
  have samePairs (A : Finset (ZMod 17)) (a b c : ZMod 17) :
      pairs A a b c = solutionPairs A a b c := by
    have equation_eq (u v : ZMod 17) :
        equation a b c u v = a * u * v + b * (u + v) + c := by
      unfold equation <;> ring
    apply Finset.ext
    intro t
    simp only [pairs, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨_, u, v, hu, hv, huv, ht, hz⟩
      refine mem_solutionPairs.mpr
        ⟨u, v, hu, hv, huv, ?_, (equation_eq u v).trans hz⟩
      first | exact ht | exact ht.symm
    · intro ht'
      obtain ⟨u, v, hu, hv, huv, ht, hz⟩ := mem_solutionPairs.mp ht'
      have hpair : t = {u, v} := by
        first | exact ht | exact ht.symm
      refine ⟨?_, u, v, hu, hv, huv, hpair, (equation_eq u v).symm.trans hz⟩
      intro x hx
      rw [hpair] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hu
      · exact hv
  have good_iff (A : Finset (ZMod 17)) :
      good A ↔ D5.S3.Arith.FiniteFields.ProjectiveSidon17.IsProjectiveTwoSidon A := by
    change (∀ a b c : ZMod 17, b ^ 2 - a * c ≠ 0 → (pairs A a b c).card ≤ 2) ↔
      (∀ a b c : ZMod 17, b ^ 2 - a * c ≠ 0 →
        (solutionPairs A a b c).card ≤ 2)
    simp only [samePairs]
  obtain ⟨witness_card, witness_good, upper⟩ :=
    D5.S3.Arith.FiniteFields.ProjectiveSidon17.result
  change (∃ A : Finset (ZMod 17), A.card = 6 ∧ good A) ∧
    ∀ A : Finset (ZMod 17), good A → A.card ≤ 6
  exact ⟨⟨{0, 1, 4, 8, 11, 16}, witness_card, (good_iff _).mpr witness_good⟩,
    fun A hA => upper A ((good_iff A).mp hA)⟩
