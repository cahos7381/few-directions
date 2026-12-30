/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichPower

/-!
# Few fixed-ratio triples when all lines have subpolynomial size
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

variable {A X P Q U : Finset ℂ} {K n L M C B s b t u : ℕ} {d x y : ℂ}

open Dilations

section Counts

variable {ι τ : Type*}

theorem mixed (S : Finset ι) (f g : ι → τ) :
    ((S ×ˢ S).filter fun e => f e.1 = g e.2).card^2 ≤ energy S f * energy S g := by
  let V := S.image f ∪ S.image g
  have hf (x) (hx : x ∈ S) : f x ∈ V := mem_union_left _ (mem_image_of_mem _ hx)
  have hg (x) (hx : x ∈ S) : g x ∈ V := mem_union_right _ (mem_image_of_mem _ hx)
  have he : ((S ×ˢ S).filter fun e => f e.1 = g e.2).card =
      ∑ x ∈ S, freq S g (f x) := by
    unfold freq
    simp only [card_as_sum]
    rw [sum_product]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [eq_comm]
  have h : ((S ×ˢ S).filter fun e => f e.1 = g e.2).card =
      ∑ y ∈ V, freq S f y * freq S g y := by
    rw [he,←sum_fiberwise_of_maps_to hf (fun x => freq S g (f x))]
    apply sum_congr rfl
    intro y _
    rw [sum_congr rfl (fun _ hx => congrArg (freq S g) (mem_filter.mp hx).2),
      sum_const,smul_eq_mul]
    rfl
  rw [h,←freq_sq_sum hf,←freq_sq_sum hg]
  exact sum_mul_sq_le_sq_mul_sq V (freq S f) (freq S g)

end Counts

def diff (a : ℝ) (e : ℂ × ℂ) : ℂ := a • (e.1-e.2)

theorem diff_energy {a : ℝ} (ha : a ≠ 0) :
    energy (P ×ˢ P) (diff a) ≤ additive P := by
  let send := fun t : (ℂ × ℂ) × ℂ × ℂ => ((t.1.1,t.2.2),(t.2.1,t.1.2))
  apply card_le_card_of_injOn send
  · rintro ⟨⟨x,y⟩,⟨z,w⟩⟩ ht
    obtain ⟨hx,hz,he⟩ := eq_mem.mp ht
    obtain ⟨hx,hy⟩ := mem_product.mp hx
    obtain ⟨hz,hw⟩ := mem_product.mp hz
    refine eq_mem.mpr ⟨mem_product.mpr ⟨hx,hw⟩,mem_product.mpr ⟨hz,hy⟩,?_⟩
    exact sub_eq_sub_iff_add_eq_add.mp (smul_right_injective ℂ ha he)
  intro x _ y _ he
  simp only [send,Prod.mk.injEq] at he
  exact Prod.ext (Prod.ext he.1.1 he.2.2) (Prod.ext he.2.1 he.1.2)

def combine (a b : ℝ) (e : ℂ × ℂ) := a • e.1 + b • e.2

theorem combine_energy {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    energy (P ×ˢ P) (combine a b) ≤ additive P := by
  let S := P ×ˢ P
  let H := (S ×ˢ S).filter fun e => diff a e.1 = diff b e.2
  have hh : H.card ≤ additive P := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    exact (mixed S (diff a) (diff b)).trans
      ((Nat.mul_le_mul (diff_energy ha) (diff_energy hb)).trans_eq (sq _).symm)
  let send := fun t : (ℂ × ℂ) × ℂ × ℂ => ((t.1.1,t.2.1),(t.2.2,t.1.2))
  apply le_trans _ hh
  apply card_le_card_of_injOn send
  · rintro ⟨⟨x,y⟩,⟨z,w⟩⟩ ht
    obtain ⟨hx,hz,he⟩ := eq_mem.mp ht
    obtain ⟨hx,hy⟩ := mem_product.mp hx
    obtain ⟨hz,hw⟩ := mem_product.mp hz
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hx,hz⟩,
      mem_product.mpr ⟨hw,hy⟩⟩,?_⟩
    dsimp only [send,diff]
    rw [smul_sub,smul_sub,sub_eq_sub_iff_add_eq_add,add_comm (b • w)]
    exact he
  intro x _ y _ he
  simp only [send,Prod.mk.injEq] at he
  exact Prod.ext (Prod.ext he.1.1 he.2.2) (Prod.ext he.1.2 he.2.1)

def triples (P : Finset ℂ) (a : ℝ) :=
  (P ×ˢ P).filter fun e => combine (1-a) a e ∈ P

theorem triples_bound {a : ℝ} (ha : a ≠ 0) (hb : a ≠ 1) :
    (triples P a).card^2 ≤ P.card * additive P := by
  have hs : (triples P a).image (combine (1-a) a) ⊆ P :=
    image_subset_iff.mpr (fun _ hx => (mem_filter.mp hx).2)
  exact (image_bound _ _).trans
    (Nat.mul_le_mul (card_le_card hs) ((energy_sub (filter_subset ..) _).trans
      (combine_energy (sub_ne_zero.mpr hb.symm) ha)))

theorem triples_power {a : ℝ} (ha : a ≠ 0) (hb : a ≠ 1) (hl : LineBound P B)
    (hm : P.card^2 ≤ C*(triples P a).card) :
    P.card ≤ (B+1)^power (C^2) := by
  rcases Nat.eq_zero_or_pos P.card with hn|hn
  · exact hn.le.trans (Nat.zero_le _)
  apply energy_power hl
  apply Nat.le_of_mul_le_mul_left _ hn
  have hc := Nat.pow_le_pow_left hm 2
  rw [mul_pow] at hc
  exact (show P.card*P.card^3=(P.card^2)^2 by ring).trans_le
    ((hc.trans (Nat.mul_le_mul_left _ (triples_bound ha hb))).trans_eq (by ring))

theorem sparse_triples {a : ℝ} (ha : a ≠ 0) (hb : a ≠ 1)
    (hl : LineBound P B) (hn : (B+1)^power (C^2) < P.card) :
    C*(triples P a).card < P.card^2 :=
  lt_of_not_ge (fun he => hn.not_ge (triples_power ha hb hl he))

end Directions.BandGap.Lift.Rich
