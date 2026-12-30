/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.GramEllipse
/-!
# The positive branch at equality is a geometric progression
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Hyper

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

variable {α β γ δ : ℝ} {X₀ Y₀ D : Finset ℝ}


theorem plus_small (hc : (X₀+X₀).card<2*X₀.card) :
    ∃ r δ : ℝ, 0<δ ∧ X₀=ruler r δ X₀.card := by
  have hn := card_pos.mp (show 0<X₀.card by omega)
  obtain ⟨l,hl,hlo⟩ := X₀.exists_min_image id hn
  obtain ⟨r,hr,hhi⟩ := X₀.exists_max_image id hn
  simp only [id_eq] at hlo hhi
  let U := X₀.image (l+·)
  let V := X₀.image (r+·)
  have hi : (U∩V).card≤1 := by
    have h : ∀ u∈U∩V, u=l+r := by
      intro u hu
      obtain ⟨hu,hv⟩ := mem_inter.mp hu
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      obtain ⟨y,hy,e⟩ := mem_image.mp hv
      linarith [hhi x hx,hlo y hy]
    exact card_le_one.mpr fun _ hx _ hy => (h _ hx).trans (h _ hy).symm
  have hu : U.card=X₀.card := card_image_of_injective _ (add_right_injective _)
  have hv : V.card=X₀.card := card_image_of_injective _ (add_right_injective _)
  have he : U∪V=X₀+X₀ := by
    have := card_union_add_card_inter U V
    exact eq_of_subset_of_card_le (union_subset
      (image_subset_iff.mpr (fun _ hx => add_mem_add hl hx))
      (image_subset_iff.mpr (fun _ hx => add_mem_add hr hx))) (by omega)
  refine ⟨r,ruler_of_rows hl hr hlo hhi ?_⟩
  intro x hx y hy
  have hh := add_mem_add hx hy
  rw [←he,mem_union] at hh
  rcases hh with h|h
  · obtain ⟨z,hz,hh⟩ := mem_image.mp h
    exact .inl ⟨z,hz,hh.symm⟩
  obtain ⟨z,hz,hh⟩ := mem_image.mp h
  exact .inr ⟨z,hz,hh.symm⟩

def stepSet (α β : ℝ) (k : ℕ) := (range k).image (fun i : ℕ => α*β^i)

theorem progression (hp : ∀ x∈X₀, 0<x) (hm : (X₀*X₀).card<2*X₀.card) :
    ∃ α β : ℝ, 0<α ∧ 1<β ∧ X₀=stepSet α β X₀.card := by
  let L := X₀.image (fun x => -Real.log x)
  have h₁ : L.card=X₀.card := card_image_of_injOn
    fun _ hx _ hy e => Real.log_injOn_pos (hp _ hx) (hp _ hy) (neg_inj.mp e)
  have h₂ : L+L⊆(X₀*X₀).image (fun x => -Real.log x) := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨_,mul_mem_mul hx hy,by
      simp only [Real.log_mul (hp x hx).ne' (hp y hy).ne',neg_add]⟩
  have h₃ := (card_le_card h₂).trans card_image_le
  obtain ⟨r,δ,hδ,he⟩ := plus_small (X₀:=L) (by omega)
  have hi : L.image (fun x => Real.exp (-x))=X₀ := by
    rw [show L=X₀.image (fun x => -Real.log x) from rfl,image_image]
    exact (show _=X₀.image (fun x => x) from image_congr fun x hx => by simp [Real.exp_log (hp x hx)]).trans image_id'
  refine ⟨Real.exp (-r),Real.exp δ,Real.exp_pos _,Real.one_lt_exp_iff.mpr hδ,?_⟩
  rw [h₁] at he
  rw [he,ruler,image_image] at hi
  exact hi.symm.trans (image_congr fun i _ => by
    rw [Function.comp_apply,neg_sub,sub_eq_neg_add,Real.exp_add,Real.exp_natCast_mul])

def pos (P : Finset ℂ) := P.filter (fun x => 0<x.re)

theorem size_pos (ha : ∀ x∈P, Hyp x) (hs : Symmetric P) :
    2*(pos P).card=P.card := by
  have he : (pos P).image (-·)=P.filter (fun x => ¬0<x.re) := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨hx,hi⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hs x hx,by rw [Complex.neg_re];linarith⟩
    intro hz
    obtain ⟨hz,hi⟩ := mem_filter.mp hz
    have hn := (le_of_not_gt hi).lt_of_ne (ha _ hz).re_ne_zero
    exact mem_image.mpr ⟨-z,mem_filter.mpr ⟨hs _ hz,by simpa using hn⟩,neg_neg _⟩
  have hc : (pos P).card+(P.filter (fun x => ¬0<x.re)).card=P.card :=
    card_filter_add_card_filter_not _
  rwa [←he,card_image_of_injective _ neg_injective,←two_mul] at hc

theorem product_small (ha : ∀ x∈P, Hyp x) (hs : Symmetric P)
    (hm : (codes P).card+4=2*P.card) :
    let X := (pos P).image Complex.re
    (X*X).card<2*X.card := by
  let X := (pos P).image Complex.re
  let D := inverseAxis P
  let Dp := D.filter (fun r => 0 < r)
  let Dn := D.filter (fun r => ¬0 < r)
  have hpos : ∀ x∈pos P, 0<x.re := fun _ hx => (mem_filter.mp hx).2
  have hp : pos P⊆P := filter_subset ..
  have hi : Set.InjOn Complex.re ↑(pos P) :=
    fun _ hx _ hy => (ha _ (hp hx)).eq (ha _ (hp hy))
  have hall : ∀ x∈P, ∀ y∈P, x≠y → x.re*y.re ∈ D := fun _ hx _ hy hn =>
    mem_image.mpr ⟨_,mem_image_of_mem _ (code_sub_mem hx hy hn),(ha _ hx).slope (ha _ hy) hn⟩
  have h₁ := ordered_restricted (D:=Dp) hi (op:=(·*·))
    (fun x hx _ _ h => mul_lt_mul_of_pos_left h (hpos _ hx)) mul_comm
    (fun _ hx _ hy h => mem_filter.mpr
      ⟨hall _ (hp hx) _ (hp hy) h,mul_pos (hpos _ hx) (hpos _ hy)⟩)
  have h₂ : X*X⊆Dn.image (-·) := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    have ht : (-y).re<0 := by simp [hpos _ hy]
    have hv := hall x (hp hx) _ (hs _ (hp hy))
      (fun h => (ht.trans (hpos _ hx)).ne (congrArg Complex.re h.symm))
    exact mem_image.mpr ⟨_,mem_filter.mpr
      ⟨hv,not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (hpos _ hx).le ht.le)⟩,by simp⟩
  have h₃ := (card_le_card h₂).trans card_image_le
  have h₄ : Dp.card+Dn.card=D.card := card_filter_add_card_filter_not _
  have h₅ : D.card≤(codes P).card := card_image_le.trans card_image_le
  have h₆ := size_pos ha hs
  have h₇ : X.card=(pos P).card := card_image_of_injOn hi
  change (X*X).card<2*X.card
  omega

end Directions.BandGap.Lift.Drop.Gram.Hyper
