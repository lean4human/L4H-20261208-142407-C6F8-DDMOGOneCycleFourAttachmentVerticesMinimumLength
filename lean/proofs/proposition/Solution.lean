-- trureturing-ref: fa51ab2f6d3aeec3b694ef1eaed3d4bcc4870bd7
import Target
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.Minimum

open scoped BigOperators
open Finset D5.S3.Combinatorics.EdgeLabeling
open DDMOGThreeNodeOrnaments DDMOGFourNodeOneCycle.Minimum

/-- Positive consecutive labels force the common integer weight to be zero.
Each arc contributes cancelling products of its two endpoint labels. -/
private theorem ddmLabeling_iff {V : Type} [Fintype V] (G : Digraph V) (g : V → ℤ) :
    FourNodeOneCycle.IsDDMLabeling G g ↔ AceskaLortRippergerSparsest14.IsDDMLabeling G g := by
  constructor
  · rintro ⟨hlabels, k, hk⟩
    refine ⟨hlabels, 0, fun v => ?_⟩
    change FourNodeOneCycle.weight G g v = 0
    let : Nonempty V := ⟨v⟩
    have hpos : 0 < ∑ u, g u := by
      refine sum_pos (fun u _ => ?_) univ_nonempty
      have hu := (hlabels.mapsTo (Set.mem_univ u)).1
      omega
    have hcancel : (∑ u, g u * FourNodeOneCycle.weight G g u) = 0 := by
      classical
      simp only [FourNodeOneCycle.weight, Set.mem_ofPred_eq, mul_sub, mul_sum, sum_sub_distrib]
      apply sub_eq_zero.mpr
      rw [sum_comm]
      refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
      split <;> simp [mul_comm]
    simp only [hk, ← sum_mul] at hcancel
    exact (hk v).trans ((mul_eq_zero.mp hcancel).resolve_left (ne_of_gt hpos))
  · rintro ⟨hlabels, k, hk⟩
    exact ⟨hlabels, (k : ℤ), hk⟩

private theorem attachment_iff {V : Type} [Fintype V] {L : ℕ} [NeZero L]
    (G : Digraph V) (g : V → ℤ) (h : FourNodeOneCycle.Positions L → ℤ) :
    FourNodeOneCycle.IsAttachment G g (FourNodeOneCycle.cycle L) h ↔
      WeightedSum.UnshiftedAttachment 4 G g (WeightedSum.cycles 1 L) h := by
  unfold FourNodeOneCycle.IsAttachment
  rw [ddmLabeling_iff] <;> rfl

theorem wishpool_solution : wishpool_target_prop := by
  have upstream := oneCycle_fourNode_minimum
  refine ⟨?_, ?_⟩
  · obtain ⟨hG, hg, h, hh⟩ := upstream.2
    exact ⟨by decide, Fin 4, inferInstance, ⊥, fun i => i.val + 1, h,
      hG, (ddmLabeling_iff _ _).mpr hg, (attachment_iff _ _ _).mpr hh⟩
  · intro L hLfeasible
    obtain ⟨hL, V, _, G, g, h, hG, hg, hh⟩ := hLfeasible
    letI : NeZero L := ⟨by omega⟩
    exact ((upstream.1 G g hG ((ddmLabeling_iff _ _).mp hg)).2 L
      ⟨hL, h, (attachment_iff _ _ _).mp hh⟩).2
