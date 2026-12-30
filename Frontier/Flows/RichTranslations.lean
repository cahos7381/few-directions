/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichScales

/-!
# Scale fibers, translations, and conjugation
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

variable {A X P Q U : Finset ℂ} {K n L M C B s b t u : ℕ} {d x y : ℂ}

open Motion

variable {H : Finset Motion} {r : ℝ}

def shifts (H : Finset Motion) := (H.filter fun g => g.scale = 1).image offset

theorem mem_shifts : x ∈ shifts H ↔ shift x ∈ H := by
  constructor
  · intro hx
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hx
    obtain ⟨hg,hs⟩ := mem_filter.mp hg
    rwa [eq_shift hs]
  exact fun hx => mem_image.mpr ⟨_,mem_filter.mpr ⟨hx,rfl⟩,rfl⟩

theorem scales_pos (hh : H.Nonempty) : 0 < (H.image scale).card :=
  card_pos.mpr (hh.image _)

theorem scales_ne (H : Finset Motion) (r : ℝ) (hr : r ∈ H.image scale) : r ≠ 0 := by
  obtain ⟨g,_,rfl⟩ := mem_image.mp hr
  exact g.nz

theorem shifts_lower (hs : ∀ h ∈ H, h⁻¹ ∈ H) :
    H.card ≤ (shifts (H^2)).card*(H.image scale).card := by
  rw [←card_product]
  choose! g hg using fun r (hr : r ∈ H.image scale) => mem_image.mp hr
  apply card_le_card_of_injOn (fun h : Motion => ((h*(g h.scale)⁻¹).offset,h.scale))
  · intro h hh
    have ht := mem_image_of_mem scale hh
    obtain ⟨hg',hr⟩ := hg _ ht
    rw [sq]
    exact mem_product.mpr ⟨mem_image_of_mem _ (mem_filter.mpr
      ⟨mul_mem_mul hh (hs _ hg'),by rw [scale_mul,scale_inv,hr,mul_inv_cancel₀ h.nz]⟩),ht⟩
  intro h hh u hu he
  have h₁ := (Prod.mk.inj he).1
  have h₂ := (Prod.mk.inj he).2
  rw [h₂] at h₁
  exact mul_right_cancel (Motion.ext (by simp [h₂]) h₁)

theorem shifts_upper (H : Finset Motion) (s : ℕ) :
    (shifts (H^s)).card*(H.image scale).card ≤ (H^(s+1)).card := by
  rw [←card_product,pow_succ]
  choose! g hg using fun r (hr : r ∈ H.image scale) => mem_image.mp hr
  apply card_le_card_of_injOn (fun v : ℂ × ℝ => shift v.1 * g v.2)
  · intro v hv
    obtain ⟨hx,hr⟩ := mem_product.mp hv
    exact mul_mem_mul (mem_shifts.mp hx) (hg _ hr).1
  rintro ⟨x,t⟩ hx ⟨y,r⟩ hy he
  change shift x * g t = shift y * g r at he
  have h := congrArg scale he
  rw [scale_mul,scale_mul,(hg t (mem_product.mp hx).2).2,(hg r (mem_product.mp hy).2).2,
    scale_shift,scale_shift,one_mul,one_mul] at h
  subst t
  exact Prod.ext (shift_injective (mul_right_cancel he)) rfl

theorem scales_into_shifts (hs : ∀ h ∈ H, h⁻¹ ∈ H) (hr : r ∈ H.image scale) :
    scaleSum (shifts (H^2)) r ⊆ shifts (H^6) := by
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hr
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  rw [mem_shifts,shift_add,←conjugate,show (6:ℕ)=2+((1+2)+1) by decide,pow_add,
    pow_succ H (1+2),pow_add H 1 2,pow_one]
  exact mul_mem_mul (mem_shifts.mp hx)
    (mul_mem_mul (mul_mem_mul hg (mem_shifts.mp hv)) (hs _ hg))

theorem scales_or_shifts (hs : ∀ h ∈ H, h⁻¹ ∈ H) (hh : H.Nonempty) (hc : 0 < C)
    (he : (H^7).card ≤ C*H.card) :
    (H.image scale).card ≤ 290*C^3 ∨ (shifts (H^2)).card < 6*C := by
  by_cases hn : 6*C ≤ (shifts (H^2)).card
  · left
    apply scales_small (scales_ne H) hc hn
    intro r hr
    apply Nat.le_of_mul_le_mul_right _ (scales_pos hh)
    rw [mul_assoc]
    exact ((Nat.mul_le_mul_right _ (card_le_card (scales_into_shifts hs hr))).trans
      (shifts_upper H 6)).trans (he.trans (Nat.mul_le_mul_left _ (shifts_lower hs)))
  exact Or.inr (lt_of_not_ge hn)

end Directions.BandGap.Lift.Rich
