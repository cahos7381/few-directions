module

public import Addenda.Asymptotics.Power28Angles

/-!
# Endpoint counts for directional arcs and dense transverse strips
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

variable {P S A : Finset ℂ} {B δ : ℝ} {b Q U : ℕ} {d x z : ℂ}

def visits (P S : Finset ℂ) := P.offDiag.filter fun e => edgeCode e ∈ S

def weight (P : Finset ℂ) (d : ℂ) := (P.offDiag.filter fun e => edgeCode e = d).card

def popular (P : Finset ℂ) (b : ℕ) := (codes P).filter fun d => P.card ≤ b*weight P d

def pencil (P S : Finset ℂ) (x : ℂ) :=
  (P.erase x).filter fun y => edgeCode (x,y) ∈ S

def stripe (P : Finset ℂ) (z : ℂ) (δ : ℝ) (x : ℂ) :=
  P.filter fun y => |det z y-det z x| ≤ δ

def loadedStripe (P : Finset ℂ) (z : ℂ) (δ : ℝ) (Q : ℕ) :=
  P.filter fun x => P.card ≤ Q*(stripe P z δ x).card

theorem visits_weight (P S : Finset ℂ) :
    (visits P S).card = ∑ d ∈ S, weight P d := by
  rw [card_eq_sum_card_fiberwise (s := visits P S) (t := S) (f := edgeCode) (fun _ he => (mem_filter.mp he).2)]
  apply sum_congr rfl
  intro d hd
  unfold weight
  congr 1
  ext e
  simp only [visits,mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hd⟩,h.2⟩⟩

theorem visits_pencil (P S : Finset ℂ) :
    (visits P S).card = ∑ x ∈ P, (pencil P S x).card := by
  rw [card_eq_sum_card_fiberwise (s := visits P S) (t := P) (f := Prod.fst)
    (fun _ he => (mem_offDiag.mp (mem_filter.mp he).1).1)]
  apply sum_congr rfl
  intro x hx
  have hh : ((visits P S).filter fun e => e.1 = x) = (pencil P S x).image (Prod.mk x) := by
    ext e
    obtain ⟨p,y⟩ := e
    simp only [visits,pencil,mem_filter,mem_offDiag,mem_image,mem_erase,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hp,hy,hne⟩,hv⟩,rfl⟩
      exact ⟨y,⟨⟨hne.symm,hy⟩,hv⟩,rfl,rfl⟩
    · rintro ⟨a,⟨⟨hne,ha⟩,hv⟩,rfl,rfl⟩
      exact ⟨⟨⟨hx,ha,hne.symm⟩,hv⟩,rfl⟩
  rw [hh,card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]

theorem pencil_size (hg : General P) (hx : x ∈ P) (S : Finset ℂ) :
    (pencil P S x).card ≤ S.card := by
  apply card_le_card_of_injOn (fan x)
  · intro y hy
    rw [fan,code_sub_swap]
    exact (mem_filter.mp hy).2
  · exact (hg.fan_injective hx (erase_subset x P) (notMem_erase x P)).mono
      (coe_subset.mpr (filter_subset _ _))

theorem visits_size (hg : General P) (S : Finset ℂ) :
    (visits P S).card ≤ P.card*S.card := by
  rw [visits_pencil,← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun _ hx => pencil_size hg hx S

theorem popular_cost (hs : S ⊆ popular P b) :
    P.card*S.card ≤ b*(visits P S).card := by
  rw [visits_weight,mul_sum,mul_comm,← smul_eq_mul]
  exact (sum_const _).symm.le.trans (sum_le_sum fun d hd => (mem_filter.mp (hs hd)).2)

theorem unpopular_cost (hcap : (codes P).card ≤ 2*P.card) (b : ℕ) :
    b*(visits P (codes P \ popular P b)).card ≤ 2*P.card^2 := by
  rw [visits_weight,mul_sum]
  have hh (d) (hd : d ∈ codes P \ popular P b) : b*weight P d ≤ P.card := by
    obtain ⟨hd,hn⟩ := mem_sdiff.mp hd
    exact (lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hd,h⟩)).le
  have hs := sum_le_card_nsmul _ _ _ hh
  rw [smul_eq_mul] at hs
  exact hs.trans ((Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans hcap)).trans_eq
    (by ring))

theorem pencil_stripe (hdiam : ∀ x ∈ P, ∀ y ∈ P, ‖x-y‖ ≤ B)
    (hz : ‖z‖ = 1) (hδ : 0 < δ) (hx : x ∈ P)
    (hs : S ⊆ node A δ (code z)) :
    pencil P S x ⊆ stripe P z (δ*B) x := by
  intro y hy
  obtain ⟨hy,hh⟩ := mem_filter.mp hy
  obtain ⟨hne,hy⟩ := mem_erase.mp hy
  have hc : dist (code z) (code (x-y)) ≤ 2*δ :=
    ((mem_node.mp (hs hh)).2).trans (by linarith)
  refine mem_filter.mpr ⟨hy,?_⟩
  rw [abs_sub_comm]
  exact (height_of_label hz hne.symm hc).trans
    (mul_le_mul_of_nonneg_left (hdiam x hx y hy) hδ.le)

theorem sparse_arc (hn : 0 < P.card) (hdiam : ∀ x ∈ P, ∀ y ∈ P, ‖x-y‖ ≤ B)
    (hz : ‖z‖ = 1) (hδ : 0 < δ) (hu : Sparse P (δ*B) U) (b : ℕ) :
    (node (popular P b) δ (code z)).card ≤ b*U := by
  let S := node (popular P b) δ (code z)
  have hh : (visits P S).card ≤ P.card*U := by
    rw [visits_pencil,← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun _ hx =>
      (card_le_card (pencil_stripe hdiam hz hδ hx (show S ⊆ S from Subset.rfl))).trans
        (hu _ hz _ hx)
  exact Nat.le_of_mul_le_mul_left ((popular_cost (show S ⊆ popular P b from filter_subset _ _)).trans
    ((Nat.mul_le_mul_left _ hh).trans_eq (by ring))) hn

theorem loaded_arc (hg : General P) (hn : 0 < P.card)
    (hdiam : ∀ x ∈ P, ∀ y ∈ P, ‖x-y‖ ≤ B)
    (hz : ‖z‖ = 1) (hδ : 0 < δ) (hQ : P.card ≤ Q*(node (popular P b) δ (code z)).card) :
    P.card ≤ 2*b*(loadedStripe P z (δ*B) (2*b*Q)).card := by
  let S := node (popular P b) δ (code z)
  let F := loadedStripe P z (δ*B) (2*b*Q)
  have hs : S ⊆ popular P b := filter_subset _ _
  have hpos : 0 < S.card := Nat.pos_of_ne_zero fun h => by
    change P.card ≤ Q*S.card at hQ
    rw [h,mul_zero] at hQ
    omega
  have hu (x) (hx : x ∈ P) : 2*b*(pencil P S x).card ≤
      S.card + if P.card ≤ 2*b*Q*(stripe P z (δ*B) x).card then 2*b*S.card else 0 := by
    split
    · exact (Nat.mul_le_mul_left _ (pencil_size hg hx S)).trans (Nat.le_add_left _ _)
    · rename_i he
      rw [add_zero]
      have hb := (card_le_card (pencil_stripe hdiam hz hδ hx (show S ⊆ S from Subset.rfl)))
      have h₀ : 0 < Q := Nat.pos_of_ne_zero fun h => by rw [h,zero_mul] at hQ; omega
      apply Nat.le_of_mul_le_mul_left _ h₀
      change P.card ≤ Q*S.card at hQ
      linarith only [hQ,lt_of_not_ge he,Nat.mul_le_mul_left (2*b*Q) hb]
  have hh := sum_le_sum hu
  rw [← mul_sum,← visits_pencil,sum_add_distrib,← sum_filter,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul] at hh
  change 2*b*(visits P S).card ≤ P.card*S.card + F.card*(2*b*S.card) at hh
  apply Nat.le_of_mul_le_mul_right _ hpos
  change P.card*S.card ≤ 2*b*F.card*S.card
  linarith only [popular_cost hs,hh]

end Directions.BandGap.Escape28.Power28

