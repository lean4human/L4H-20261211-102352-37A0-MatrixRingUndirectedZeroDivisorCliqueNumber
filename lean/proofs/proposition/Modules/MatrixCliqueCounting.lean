import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

open Finset

namespace MatrixCliqueCounting

lemma sumPowersetWeight {α : Type*} [DecidableEq α] (s : Finset α) (b : ℤ) :
    ∑ t ∈ s.powerset, b ^ t.card = (b + 1) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_powerset_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have hs : ∑ t ∈ s.powerset, b ^ (insert a t).card =
        (∑ t ∈ s.powerset, b ^ t.card) * b := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t ht
      have hat : a ∉ t := fun hat => ha (Finset.mem_powerset.mp ht hat)
      rw [Finset.card_insert_of_notMem hat, pow_succ]
    rw [hs, ih]
    ring

lemma sumSupersetsWeight {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) (b : ℤ) :
    ∑ t ∈ (Finset.univ : Finset (Finset α)).filter (fun t => s ⊆ t), b ^ t.card =
      b ^ s.card * (b + 1) ^ (Fintype.card α - s.card) := by
  have hdiff : ((Finset.univ : Finset α) \ s).card = Fintype.card α - s.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  rw [← hdiff, ← sumPowersetWeight, Finset.mul_sum]
  symm
  apply Finset.sum_nbij (fun u => s ∪ u)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Finset.subset_union_left
  · intro u hu v hv huv
    have erase (x : Finset α) (hx : x ∈ ((Finset.univ : Finset α) \ s).powerset) :
        (s ∪ x) \ s = x := by
      ext a
      have hx' := Finset.mem_powerset.mp hx
      by_cases ha : a ∈ s
      · have hax : a ∉ x := fun h => (Finset.mem_sdiff.mp (hx' h)).2 ha
        simp [ha, hax]
      · simp [ha]
    change s ∪ u = s ∪ v at huv
    rw [← erase u hu, ← erase v hv, huv]
  · intro t ht
    have hst := (Finset.mem_filter.mp ht).2
    refine ⟨t \ s, Finset.mem_powerset.mpr ?_, ?_⟩
    · exact fun a ha => Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, (Finset.mem_sdiff.mp ha).2⟩
    · ext a
      by_cases ha : a ∈ s
      · simp [ha, hst ha]
      · simp [ha]
  · intro u hu
    rw [Finset.card_union_of_disjoint, pow_add]
    exact Finset.disjoint_left.mpr fun a ha hs =>
      (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hu hs)).2 ha

lemma logWeight {α : Type*} [Fintype α] [DecidableEq α] (a : Finset (Finset α))
    (hn : a.Nonempty) :
    let b := 2 ^ Fintype.card α + 1
    let n := a.sum fun T => b ^ T.card
    0 < n ∧ ∃ S ∈ a, S.card = Nat.log b n ∧ ∀ T ∈ a, T.card ≤ Nat.log b n := by
  dsimp only
  let b := 2 ^ Fintype.card α + 1
  let n := a.sum fun T => b ^ T.card
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image a Finset.card hn
  have hb : 0 < b := Nat.succ_pos _
  have hpow : 0 < b ^ S.card := pow_pos hb _
  have hlo : b ^ S.card ≤ n :=
    Finset.single_le_sum (f := fun T : Finset α => b ^ T.card) (fun _ _ => Nat.zero_le _) hS
  have hcount : a.card < b := by
    have hc := Finset.card_le_card (Finset.subset_univ a)
    rw [Finset.card_univ, Fintype.card_finset] at hc
    exact Nat.lt_succ_of_le hc
  have hhi : n < b ^ (S.card + 1) := by
    rw [pow_succ, Nat.mul_comm]
    exact (Finset.sum_le_card_nsmul _ _ _ (fun T hT => Nat.pow_le_pow_right hb (hmax T hT))).trans_lt
      (Nat.mul_lt_mul_of_pos_right hcount hpow)
  have hlog : Nat.log b n = S.card := Nat.log_eq_of_pow_le_of_lt_pow hlo hhi
  exact ⟨hpow.trans_le hlo, S, hS, hlog.symm, fun T hT => hlog ▸ hmax T hT⟩

def support {α : Type*} [Fintype α] [DecidableEq α] (edges : Finset (α × α)) : Finset α :=
  Finset.univ.filter fun a => ∃ e ∈ edges, a = e.1 ∨ a = e.2

def permitted {α : Type*} [Fintype α] [DecidableEq α] (edges : Finset (α × α)) :
    Finset (Finset α) :=
  edges.inf fun e => ((Finset.univ : Finset (Finset α)).filter fun t => e.1 ∈ t ∧ e.2 ∈ t)ᶜ

lemma memPermitted {α : Type*} [Fintype α] [DecidableEq α] {edges : Finset (α × α)}
    {t : Finset α} :
    t ∈ permitted edges ↔ ∀ e ∈ edges, ¬ (e.1 ∈ t ∧ e.2 ∈ t) := by
  simp [permitted, Finset.mem_inf]

lemma weightedInclusionExclusion {α : Type*} [Fintype α] [DecidableEq α]
    (edges : Finset (α × α)) (b : ℤ) :
    ∑ t ∈ permitted edges, b ^ t.card =
      ∑ s ∈ edges.powerset, (-1 : ℤ) ^ s.card * b ^ (support s).card *
        (b + 1) ^ (Fintype.card α - (support s).card) := by
  let bad : α × α → Finset (Finset α) :=
    fun e => Finset.univ.filter fun t => e.1 ∈ t ∧ e.2 ∈ t
  change ∑ t ∈ edges.inf (fun e => (bad e)ᶜ), b ^ t.card = _
  rw [Finset.inclusion_exclusion_sum_inf_compl]
  apply Finset.sum_congr rfl
  intro s hs
  have heq : s.inf bad = (Finset.univ : Finset (Finset α)).filter (fun t => support s ⊆ t) := by
    ext t
    simp only [Finset.mem_inf, bad, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hall x hx
      obtain ⟨e, he, rfl | rfl⟩ := (Finset.mem_filter.mp hx).2
      · exact (hall e he).1
      · exact (hall e he).2
    · intro h e he
      exact ⟨h (by simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]
                   exact ⟨e, he, Or.inl rfl⟩),
             h (by simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]
                   exact ⟨e, he, Or.inr rfl⟩)⟩
  rw [heq, sumSupersetsWeight, zsmul_eq_mul, Int.cast_id, mul_assoc]

end MatrixCliqueCounting
