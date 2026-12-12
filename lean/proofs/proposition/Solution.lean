import Target
import MatrixCliqueCounting

theorem wishpool_solution : wishpool_target_prop := by
  classical
  unfold wishpool_target_prop
  intro F _ _ n _
  let M := Matrix (Fin n) (Fin n) F
  let associated : M → M → Prop := fun X Y =>
    ∃ U V : Units M, X = Y * (U : M) ∧ X = (V : M) * Y
  let matrices : Finset M := Finset.univ
  let forbidden : Finset (M × M) := (matrices.product matrices).filter fun e =>
    e.1 ≠ e.2 ∧ (associated e.1 e.2 ∨ (e.1 * e.2 ≠ 0 ∧ e.2 * e.1 ≠ 0))
  let base : ℕ := 2 ^ matrices.card + 1
  let total : ℤ := forbidden.powerset.sum fun edges =>
    (-1 : ℤ) ^ edges.card * (base : ℤ) ^ (MatrixCliqueCounting.support edges).card *
      ((base : ℤ) + 1) ^ (matrices.card - (MatrixCliqueCounting.support edges).card)
  let representsClique : Finset M → Prop := fun C =>
    ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → ¬ associated X Y ∧ (X * Y = 0 ∨ Y * X = 0)
  change 0 < total ∧
    (∃ C : Finset M, representsClique C ∧ C.card = Nat.log base total.toNat) ∧
    (∀ C : Finset M, representsClique C → C.card ≤ Nat.log base total.toNat)
  let permitted := MatrixCliqueCounting.permitted forbidden
  have hmem (C : Finset M) : C ∈ permitted ↔ representsClique C := by
    change C ∈ MatrixCliqueCounting.permitted forbidden ↔ _
    rw [MatrixCliqueCounting.memPermitted]
    constructor
    · intro h X hX Y hY hne
      have hbad : ¬ (associated X Y ∨ (X * Y ≠ 0 ∧ Y * X ≠ 0)) := by
        intro hb
        have hp : (X, Y) ∈ forbidden := by
          simp [forbidden, matrices, hne, hb]
        exact h (X, Y) hp ⟨hX, hY⟩
      simpa only [not_or, not_and_or, not_not] using hbad
    · intro h edge he hboth
      have hp : edge.1 ≠ edge.2 ∧
          (associated edge.1 edge.2 ∨ (edge.1 * edge.2 ≠ 0 ∧ edge.2 * edge.1 ≠ 0)) := by
        simpa [forbidden, matrices] using he
      have hc := h edge.1 hboth.1 edge.2 hboth.2 hp.1
      rcases hp.2 with ha | ⟨hXY, hYX⟩
      · exact hc.1 ha
      · exact hc.2.elim hXY hYX
  have hnonempty : permitted.Nonempty := by
    refine ⟨∅, (hmem ∅).2 ?_⟩
    simp [representsClique]
  let count : ℕ := permitted.sum fun C => base ^ C.card
  have htotal : total = (count : ℤ) := by
    simpa [total, count, matrices, permitted] using
      (MatrixCliqueCounting.weightedInclusionExclusion forbidden (base : ℤ)).symm
  have hlog := MatrixCliqueCounting.logWeight permitted hnonempty
  change 0 < count ∧ ∃ C ∈ permitted, C.card = Nat.log base count ∧
    ∀ D ∈ permitted, D.card ≤ Nat.log base count at hlog
  obtain ⟨hpos, C, hC, hsize, hmax⟩ := hlog
  rw [htotal, Int.toNat_natCast]
  exact ⟨by exact_mod_cast hpos, ⟨C, (hmem C).1 hC, hsize⟩,
    fun D hD => hmax D ((hmem D).2 hD)⟩
