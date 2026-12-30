module

public import Addenda.Asymptotics.Power28Cross

/-!
# Covering many popular labels by a bounded number of larger arcs
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

variable {ι : Type*} {P G S T : Finset ℂ} {B δ α : ℝ} {b Q M : ℕ}

theorem moment (I : Finset ι) (F : ι → Finset ℂ) (hs : ∀ d ∈ I, F d ⊆ P) :
    (∑ d ∈ I, (F d).card)^2 ≤ P.card*∑ d ∈ I, ∑ e ∈ I, (F d ∩ F e).card := by
  let v := fun d x => if x ∈ F d then 1 else (0 : ℕ)
  have h₁ (d) (hd : d ∈ I) : (F d).card = ∑ x ∈ P, v d x := by
    have ha : P.filter (· ∈ F d) = F d := by
      ext x
      exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨hs _ hd h,h⟩⟩
    rw [← congrArg Finset.card ha,card_filter]
  have h₂ (d) (hd : d ∈ I) (e) : (F d ∩ F e).card = ∑ x ∈ P, v d x*v e x := by
    have ha : P.filter (· ∈ F d ∩ F e) = F d ∩ F e := by
      ext x
      exact ⟨fun h => (mem_filter.mp h).2,fun h =>
        mem_filter.mpr ⟨hs _ hd (mem_inter.mp h).1,h⟩⟩
    rw [← congrArg Finset.card ha,card_filter]
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ F d <;> simp [v,hx]
  have hh := sum_mul_sq_le_sq_mul_sq P (fun _ => 1) (fun x => ∑ d ∈ I, v d x)
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at hh
  rw [sum_congr rfl h₁,sum_comm]
  apply hh.trans
  apply Nat.mul_le_mul_left
  simp_rw [sq,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro d hd
  rw [sum_comm]
  exact sum_le_sum fun e _ => (h₂ d hd e).ge

theorem packing_bound (I : Finset ι) (F : ι → Finset ℂ) (hp : 0 < P.card)
    (hs : ∀ d ∈ I, F d ⊆ P) (hl : ∀ d ∈ I, P.card ≤ 4*b*(F d).card)
    (hu : ∀ d ∈ I, ∀ e ∈ I, d ≠ e → 64*b^2*(F d ∩ F e).card ≤ P.card) :
    I.card ≤ 32*b^2 := by
  have h₁ := sum_le_sum hl
  rw [sum_const,smul_eq_mul,← mul_sum] at h₁
  have h₂ (d) (hd : d ∈ I) :
      64*b^2*(∑ e ∈ I, (F d ∩ F e).card) ≤
        I.card*P.card + 64*b^2*P.card := by
    have hh (e) (he : e ∈ I) : 64*b^2*(F d ∩ F e).card ≤
        P.card + if e=d then 64*b^2*P.card else 0 := by
      split
      · exact (Nat.mul_le_mul_left _ (card_le_card
          (inter_subset_left.trans (hs _ hd)))).trans (Nat.le_add_left _ _)
      · rw [add_zero]
        exact hu _ hd _ he (Ne.symm (by assumption))
    rw [mul_sum]
    apply (sum_le_sum hh).trans
    rw [sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq',ite_eq_left hd]
  have h₃ := sum_le_sum h₂
  rw [← mul_sum,sum_const,smul_eq_mul] at h₃
  rcases I.eq_empty_or_nonempty with he|he
  · simp [he]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 3*I.card*P.card^2 by
    have := card_pos.mpr he; positivity)
  linarith only [Nat.pow_le_pow_left h₁ 2,Nat.mul_le_mul_left (64*b^2)
    (moment I F hs),Nat.mul_le_mul_left P.card h₃, Nat.zero_le (I.card*b^2*P.card^2)]

def thick (P : Finset ℂ) (b : ℕ) (r : ℝ) (Q : ℕ) :=
  (popular P b).filter fun d => P.card ≤ Q*(node (popular P b) r d).card

theorem thick_packing (hgen : General P) (hp : 0 < P.card)
    (hdiam : ∀ x ∈ P, ∀ y ∈ P, ‖x-y‖ ≤ B) (hB : 0 < B)
    (hg : CleanAt P G α (8*δ*B)) (gs : G ⊆ P) (hgood : 4*b*(P \ G).card ≤ P.card)
    (hδ : 0 < δ) (hn : Q^8 ≤ P.card)
    (ht : (Q:ℝ)^8*(8*δ*B)^α ≤ 1) (hb : 8*b ≤ Q) (hq : 0 < Q)
    (hT : T ⊆ thick P b (δ^2) Q) (hsep : BandGap.Apart T (δ/2)) :
    T.card ≤ 32*b^2 := by
  have hsub : T ⊆ codes P := hT.trans ((filter_subset _ _).trans (filter_subset _ _))
  obtain ⟨Z,hz⟩ := representatives hsub
  let F := fun d => dense P G (Z d) (δ^2*B) (2*b*Q)
  refine packing_bound T F hp (fun _ _ => inter_subset_left.trans gs) ?_ ?_
  · intro d hd
    obtain ⟨hz₁,hz₂⟩ := hz d hd
    have hQ : P.card ≤ Q*(node (popular P b) (δ^2) (code (Z d))).card := by
      rw [hz₂]
      exact (mem_filter.mp (hT hd)).2
    have hh := loaded_arc hgen hp hdiam hz₁ (by positivity) hQ
    have hh' : loadedStripe P (Z d) (δ^2*B) (2*b*Q) ⊆ F d ∪ (P \ G) := by
      intro x hx
      by_cases hx' : x ∈ G
      · exact mem_union_left _ (mem_inter.mpr ⟨hx',hx⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp hx).1,hx'⟩)
    linarith only [hgood,hh,Nat.mul_le_mul_left b ((card_le_card hh').trans (card_union_le ..))]
  intro d hd e he hne
  apply dense_intersection hg gs (hz _ hd).1 (hz _ he).1 hδ hB _ hp hn ht hb hq
  rw [(hz _ hd).2,(hz _ he).2]
  have hh : 2*(δ/2) < dist d e := hsep hd he hne
  linarith

theorem thick_cover (hgen : General P) (hp : 0 < P.card)
    (hdiam : ∀ x ∈ P, ∀ y ∈ P, ‖x-y‖ ≤ B) (hB : 0 < B)
    (hg : CleanAt P G α (8*δ*B)) (gs : G ⊆ P) (hgood : 4*b*(P \ G).card ≤ P.card)
    (hδ : 0 < δ) (hn : Q^8 ≤ P.card)
    (ht : (Q:ℝ)^8*(8*δ*B)^α ≤ 1) (hb : 8*b ≤ Q) (hq : 0 < Q)
    (hS : S ⊆ thick P b (δ^2) Q)
    (hm : ∀ d ∈ S, (node (popular P b) δ d).card ≤ M) :
    S.card ≤ 32*b^2*M := by
  obtain ⟨T,hT,hsep,hc⟩ := net S (by positivity : 0 ≤ δ/2)
  have hsize := thick_packing hgen hp hdiam hB hg gs hgood hδ hn ht hb hq (hT.trans hS) hsep
  have hsub : S ⊆ caps (popular P b) T δ := by
    intro d hd
    obtain ⟨e,he,hde⟩ := hc d hd
    exact mem_biUnion.mpr ⟨e,he,mem_node.mpr ⟨(mem_filter.mp (hS hd)).1,by linarith⟩⟩
  have hh := sum_le_card_nsmul _ _ _ (fun d hd => hm d (hT hd))
  rw [smul_eq_mul] at hh
  exact ((card_le_card hsub).trans card_biUnion_le).trans (hh.trans (Nat.mul_le_mul_right _ hsize))

end Directions.BandGap.Escape28.Power28

