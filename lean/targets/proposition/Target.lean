import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    ∀ (F : Type) [Field F] [Fintype F] (n : ℕ), 0 < n →
      let M := Matrix (Fin n) (Fin n) F
      let associated : M → M → Prop := fun X Y =>
        ∃ U V : Units M, X = Y * (U : M) ∧ X = (V : M) * Y
      let matrices : Finset M := Finset.univ
      let forbidden : Finset (M × M) := (matrices.product matrices).filter fun e =>
        e.1 ≠ e.2 ∧ (associated e.1 e.2 ∨ (e.1 * e.2 ≠ 0 ∧ e.2 * e.1 ≠ 0))
      let matrixCount := matrices.card
      let base : ℕ := 2 ^ matrixCount + 1
      let total : ℤ := forbidden.powerset.sum fun edges =>
        let support := matrices.filter fun X => ∃ e ∈ edges, X = e.1 ∨ X = e.2
        (-1 : ℤ) ^ edges.card * (base : ℤ) ^ support.card *
          ((base : ℤ) + 1) ^ (matrixCount - support.card)
      let size := Nat.log base total.toNat
      let representsClique : Finset M → Prop := fun C =>
        ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → ¬ associated X Y ∧ (X * Y = 0 ∨ Y * X = 0)
      0 < total ∧
        (∃ C : Finset M, representsClique C ∧ C.card = size) ∧
        (∀ C : Finset M, representsClique C → C.card ≤ size)
