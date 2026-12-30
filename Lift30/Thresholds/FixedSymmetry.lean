/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.FixedBoundary
/-!
# A unique one-point completion by central symmetry
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q : Finset ℂ} {p c b : ℂ}

/-- Here c is twice the centre. -/
def Paired (P : Finset ℂ) (c : ℂ) : Prop :=
  ∀ x∈P, c-x∈P ∧ c-x≠x

def Repairs (P : Finset ℂ) (z : ℂ) : Prop :=
  z∉P ∧ ∃ c, Paired (insert z P) c

theorem twin_paired (h : Twin.Valid t p) : Paired (Twin.config t p) 0 := by
  intro x hx
  rw [zero_sub]
  rcases Twin.mem.mp hx with rfl|rfl|hr
  · rw [neg_neg]
    exact ⟨Twin.pos_mem,fun e => h.nz (neg_eq_self.mp e.symm)⟩
  · exact ⟨Twin.neg_mem,fun e => h.nz (neg_eq_self.mp e)⟩
  exact ⟨Twin.sub (h.neg hr),fun e => unit_ne (roots_unit h.pos hr) (neg_eq_self.mp e)⟩

theorem Paired.image (h : Paired P c) (F : PlaneMap) : Paired (P.image F) (F c+F 0) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  have he : F c+F 0-F y=F (c-y) := by
    rw [affine_linear F c,affine_linear F y,affine_linear F (c-y),map_sub]
    ring
  rw [he]
  exact ⟨mem_image_of_mem _ (h _ hy).1,F.injective.ne (h _ hy).2⟩

theorem Paired.completion (h : Paired (insert z P) c) : c-z∈P := by
  obtain ⟨hm,he⟩ := h z (mem_insert_self ..)
  exact (mem_insert.mp hm).resolve_left he

theorem Repairs.arithmetic (hr : Repairs P z) (hn : 2≤P.card) :
    ∃ x∈P, ∃ y∈P, ∃ a∈P, z=x+y-a := by
  obtain ⟨_,c,h⟩ := hr
  obtain ⟨x,hx,hx'⟩ := exists_mem_ne hn (c-z)
  have hy : c-x∈P := by
    refine (mem_insert.mp (h _ (mem_insert_of_mem hx)).1).resolve_left ?_
    intro he
    apply hx'
    rw [←he,sub_sub_cancel]
  exact ⟨x,hx,c-x,hy,c-z,h.completion,by ring⟩

theorem Repairs.point (hr : Repairs P z) (hn : 2≤P.card)
    (hp : ∀ x∈P, PointOver K x) : PointOver K z := by
  obtain ⟨x,hx,y,hy,a,ha,rfl⟩ := hr.arithmetic hn
  exact point_sub (point_add (hp _ hx) (hp _ hy)) (hp _ ha)

theorem Repairs.unique (hr : Repairs P z) (hr' : Repairs P w)
    (hg : General P) (hn : 5≤P.card) : z=w := by
  obtain ⟨hz,c,h⟩ := hr
  obtain ⟨_,b,h'⟩ := hr'
  by_cases he : c=b
  · subst b
    have hx := h.completion
    have hy := (h' _ (mem_insert_of_mem hx)).1
    rw [sub_sub_cancel] at hy
    exact (mem_insert.mp hy).resolve_right hz
  let E : Finset ℂ := {c-z,b-w,c-b+w,b-c+z}
  have hE : E.card≤4 := by
    unfold E
    refine (card_insert_le ..).trans (Nat.succ_le_succ ?_)
    refine (card_insert_le ..).trans (Nat.succ_le_succ ?_)
    refine (card_insert_le ..).trans (Nat.succ_le_succ ?_)
    rw [card_singleton]
  have hex : ∃ x∈P, x∉E := by
    by_contra! hh
    have := card_le_card (show P⊆E from fun x hx => hh x hx)
    omega
  obtain ⟨x,hx,hx'⟩ := hex
  simp only [E,mem_insert,mem_singleton,not_or] at hx'
  have ha : c-x∈P := by
    refine (mem_insert.mp (h _ (mem_insert_of_mem hx)).1).resolve_left ?_
    intro e
    exact hx'.1 (by rw [←e,sub_sub_cancel])
  have hb : b-x∈P := by
    refine (mem_insert.mp (h' _ (mem_insert_of_mem hx)).1).resolve_left ?_
    intro e
    exact hx'.2.1 (by rw [←e,sub_sub_cancel])
  have hu : b-(c-x)∈P := by
    refine (mem_insert.mp (h' _ (mem_insert_of_mem ha)).1).resolve_left ?_
    intro e
    exact hx'.2.2.1 (by rw [←e];ring)
  have hv : c-(b-x)∈P := by
    refine (mem_insert.mp (h _ (mem_insert_of_mem hb)).1).resolve_left ?_
    intro e
    exact hx'.2.2.2 (by rw [←e];ring)
  have hu' : x≠b-(c-x) := fun e => he (by linear_combination e)
  have hv' : x≠c-(b-x) := fun e => he (by linear_combination -e)
  have huv : b-(c-x)≠c-(b-x) := fun e => he (by linear_combination -(1/2:ℂ) * e)
  exfalso
  apply hg _ hx _ hu _ hv hu' hv' huv
  rw [collinear_iff_code hu' hv',show b-(c-x)-x=-(c-(b-x)-x) by ring,code_neg]

theorem Polar.complete (h : Polar P t) (hc : P.card=t+1) :
    ∃ z, Repairs P z ∧ Polar (insert z P) t := by
  obtain ⟨F,p,hv,hs⟩ := h
  have hh := image_mono F.symm hs
  rw [image_affine_symm] at hh
  have h₁ : ((Twin.config t p).image F.symm \ P).card=1 := by
    rw [card_sdiff_of_subset hh,card_image_of_injective _ F.symm.injective,hv.card,hc]
    omega
  obtain ⟨z,hz⟩ := card_eq_one.mp h₁
  have h₂ := sdiff_union_of_subset hh
  rw [hz,singleton_union] at h₂
  have hz' := mem_sdiff.mp (show z∈(Twin.config t p).image F.symm \ P by rw [hz];simp)
  refine ⟨z,⟨hz'.2,_,by rw [h₂];exact (twin_paired hv).image F.symm⟩,F,p,hv,?_⟩
  rw [h₂]
  simp [image_image,Function.comp_def]

end Directions.BandGap.Lift.Drop
