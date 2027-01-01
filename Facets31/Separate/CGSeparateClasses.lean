/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.SecondLower.CGSharpHeights

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Separate

/-! Averaging on integer cosets of a dilated set preserves total
weight. Each class is represented by its dilated sites exactly once. -/

open Real Fibres Sharp Tail

variable {q x y : ℂ} {X B : Finset ℂ} {θ δ H : ℝ} {h : ℂ → ℝ}

def interior (B : Finset ℂ) (q : ℂ) := B.filter fun x => q*x∈B

def moved (X : Finset ℂ) (q : ℂ) := X.image (q*·)

def translate (B : Finset ℂ) := (B.image (·+1) \ B).card

def dilate (B : Finset ℂ) (q : ℂ) := (B.image (q*·) \ B).card

theorem moved_card (X : Finset ℂ) (hq : q≠0) : (moved X q).card=X.card :=
  card_image_of_injective _ (mul_right_injective₀ hq)

theorem moved_subset (B : Finset ℂ) (q : ℂ) : moved (interior B q) q ⊆ B :=
  image_subset_iff.mpr (fun _ hx => (mem_filter.mp hx).2)

theorem interior_card (B : Finset ℂ) (hq : q≠0) :
    dilate B q + (interior B q).card = B.card := by
  have he : (B \ interior B q).image (q*·)=B.image (q*·) \ B := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨mem_image_of_mem _ h₁,fun h => h₂ (mem_filter.mpr ⟨h₁,h⟩)⟩
    intro hy
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h₁
    exact mem_image.mpr ⟨x,mem_sdiff.mpr ⟨hx,fun h => h₂ (mem_filter.mp h).2⟩,rfl⟩
  rw [dilate,←he,card_image_of_injective _ (mul_right_injective₀ hq)]
  exact card_sdiff_add_card_eq_card (filter_subset ..)

theorem pred_image (X : Finset ℂ) (q y : ℂ) :
    moved (pred X q y) q=cell (moved X q) horizontal y := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨h₁,h₂⟩ := mem_pred.mp hx
    exact member.mpr ⟨mem_image_of_mem _ h₁,h₂⟩
  intro hz
  obtain ⟨h₁,h₂⟩ := member.mp hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h₁
  exact mem_image_of_mem _ (mem_pred.mpr ⟨hx,h₂⟩)

theorem pred_size (X : Finset ℂ) (hq : q≠0) (y : ℂ) :
    ((pred X q y).card:ℝ)=size (moved X q) horizontal y := by
  rw [size,←pred_image,moved_card _ hq]

theorem pred_nonempty (hy : y∈moved X q) : (pred X q y).Nonempty := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact ⟨x,mem_pred.mpr ⟨hx,by simp⟩⟩

theorem average_total (X : Finset ℂ) (q : ℂ) (h : ℂ → ℝ) :
    (∑ y∈moved X q, (∑ x∈pred X q y, h x)/size (moved X q) horizontal y) =
      ∑ x∈X, h x := by
  let Y := moved X q
  have he : (∑ y∈Y, (∑ x∈pred X q y,h x)/size Y horizontal y) =
      ∑ x∈X, ∑ y∈cell Y horizontal (q*x), h x/size Y horizontal y := by
    simp only [pred,cell,sum_div,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have hv : q*x-y∈horizontal ↔ y-q*x∈horizontal := by
      rw [←neg_sub y (q*x),horizontal.neg_mem_iff]
    rw [hv]
    split <;> simp
  refine he.trans (sum_congr rfl fun x hx => ?_)
  have hy : q*x∈Y := mem_image_of_mem _ hx
  have hy' := size_pos horizontal hy
  calc
    _ = ∑ _y∈cell Y horizontal (q*x), h x/size Y horizontal (q*x) := by
      refine sum_congr rfl fun y h' => ?_
      rw [size,size,same_cell Y (member.mp h').2]
    _ = _ := by
      rw [sum_const,nsmul_eq_mul]
      change size Y horizontal (q*x)*(h x/size Y horizontal (q*x))=h x
      exact mul_div_cancel₀ _ hy'.ne'

theorem entropy_step (hq : q≠0) (hh : Heights B X q δ H h) (hY : moved X q⊆B) :
    (∑ x∈X, h x)+entropy (moved X q) horizontal ≤
      (∑ y∈moved X q,h y)+(X.card:ℝ)*δ := by
  let Y := moved X q
  have h₁ (y : ℂ) (hy : y∈Y) :
      (∑ x∈pred X q y,h x)/size Y horizontal y + log (size Y horizontal y) ≤ h y+δ := by
    have he := hh.step y (hY hy) (pred_nonempty hy)
    dsimp only at he
    rw [pred_size _ hq] at he
    change _ + size Y horizontal y * log (size Y horizontal y) ≤ size Y horizontal y*(h y+δ) at he
    apply le_of_mul_le_mul_left _ (size_pos horizontal hy)
    rw [mul_add,mul_div_cancel₀ _ (size_pos horizontal hy).ne']
    exact he
  have hu := sum_le_sum h₁
  unfold Y at hu
  rw [sum_add_distrib,average_total,sum_add_distrib,sum_const,nsmul_eq_mul,moved_card _ hq] at hu
  exact hu

theorem entropy_lower (hY : X⊆B) (ht : 0<θ) :
    (X.card:ℝ)*(1+log θ) ≤ entropy X horizontal + θ*translate B := by
  have hu := end_count (A:=X) (Subset.refl _) hY
    (H:=horizontal) (AddSubgroup.mem_zmultiples (1:ℂ)) one_ne_zero
  have hc (x : ℂ) (hx : x∈X) :
      1+log θ ≤ log (size X horizontal x)+θ*(1/size X horizontal x) := by
    have hp := size_pos horizontal hx
    have hh := log_le_sub_one_of_pos (show 0<θ/size X horizontal x by positivity)
    rw [log_div ht.ne' hp.ne'] at hh
    rw [←mul_div_assoc,mul_one]
    linarith
  have hh := sum_le_sum hc
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,←mul_sum] at hh
  exact hh.trans (add_le_add_right (mul_le_mul_of_nonneg_left hu ht.le) _)

theorem component (hq : q≠0) (hh : Heights B (interior B q) q δ H h) (ht : 0<θ) :
    ((B.card:ℝ)-dilate B q)*(1+log θ-δ) ≤
      (dilate B q:ℝ)*H+θ*translate B := by
  let X := interior B q
  have hX : X ⊆ B := filter_subset ..
  have hY := moved_subset B q
  have he := entropy_step hq hh hY
  have hu := entropy_lower hY ht
  rw [moved_card _ hq] at hu
  have hc := interior_card B hq
  have hs := card_sdiff_add_card_eq_card hX
  have hs' : (B \ X).card = dilate B q := by unfold X at *;omega
  have hh' : (∑ x∈B \ X, h x) ≤ (dilate B q:ℝ)*H := by
    rw [←hs',←nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun x hx => hh.upper x (mem_sdiff.mp hx).1
  have hv := sum_sdiff hX (f:=h)
  have hw := sum_le_sum_of_subset_of_nonneg hY (f:=h)
    (fun x hx _ => hh.lower x hx)
  rw [show (B.card:ℝ)-dilate B q=X.card by
    have hx : (dilate B q:ℝ)+X.card=B.card := by exact_mod_cast hc
    linarith]
  unfold X at *
  linarith only [he,hu,hh',hv,hw]

end Directions.Critical.ComplexGap.Separate
