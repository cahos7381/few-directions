/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleGaps

/-!
# Counting widely separated points with many incident directions
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {D' : Finset ℝ} {E : Finset (ℂ × ℂ)} {Z : Finset ℂ}

def pencil (Y : Finset ℂ) (x : ℂ) := Y.image (slope x)

def bundle (Y : Finset ℂ) (D' : Finset ℝ) : Finset ℂ :=
  (Y ×ˢ D').image fun z => ⟨z.2,z.2*z.1.re-z.1.im⟩

def threshold (Y : Finset ℂ) := max 2 (Y.card/1000000)

def visible (X Y : Finset ℂ) := X.filter fun x => threshold Y ≤ (pencil Y x).card

theorem bundle_size (Y : Finset ℂ) (D' : Finset ℝ) :
    (bundle Y D').card ≤ Y.card*D'.card := card_image_le.trans_eq (card_product ..)

theorem Cross.pencil_degree (h : Cross X Y D') (hx : x ∈ X) :
    (pencil Y x).card ≤ ST.degree (bundle Y D') x := by
  apply card_le_card_of_injOn (fun s : ℝ => (⟨s,s*x.re-x.im⟩ : ℂ))
  · intro s hs
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
    obtain ⟨h₁,h₂⟩ := h _ hx _ hy
    refine mem_filter.mpr ⟨mem_image.mpr ⟨(y,slope x y),mem_product.mpr ⟨hy,h₂⟩,?_⟩,?_⟩
    · apply Complex.ext
      · rfl
      change slope x y*y.re-y.im = slope x y*x.re-x.im
      linarith [chord_equation h₁]
    change x.re*slope x y-x.im = slope x y*x.re-x.im
    ring
  intro t _ r _ he
  exact congrArg Complex.re he

theorem Cross.bundle_rich (h : Cross X Y D') :
    (threshold Y)^3*(visible X Y).card ≤
      2*(threshold Y)^2*(Y.card*D'.card) + 288*(Y.card*D'.card)^2 := by
  have h₂ : 2 ≤ threshold Y := le_max_left ..
  have ht : ∀ x ∈ visible X Y, threshold Y ≤ ST.degree (bundle Y D') x := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    exact hx'.trans (h.pencil_degree hx)
  have hs : Secants (bundle Y D') (visible X Y) := by
    intro x hx
    obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp ((show 1 < threshold Y by omega).trans_le (ht x hx))
    obtain ⟨hp,hhp⟩ := mem_filter.mp hp
    obtain ⟨hq,hhq⟩ := mem_filter.mp hq
    exact ⟨p,hp,q,hq,hpq,hhp,hhq⟩
  have hh : threshold Y*(visible X Y).card ≤ ST.inc (bundle Y D') (visible X Y) := by
    rw [ST.sum_lines]
    simpa only [sum_const,nsmul_eq_mul,mul_comm,Nat.cast_id,ST.degree] using sum_le_sum ht
  have hb := bundle_size Y D'
  rw [pow_succ,mul_assoc]
  exact (Nat.mul_le_mul_left _ hh).trans
    ((ST.rich (by omega) hs ht).trans (by gcongr))

def crossCost : ℕ := 2304*2000000^3

theorem rich_algebra (hm : n ≤ 2000000*t)
    (hn : 0 < n) (hy : n ≤ M)
    (he : t^3*M ≤ 8*t^2*(n*m) + 1152*(n*m)^2) : M*n ≤ crossCost*m^2 := by
  by_cases h : M ≤ 32000000*m
  · calc
      _ ≤ (32000000*m)*(32000000*m) := Nat.mul_le_mul h (hy.trans h)
      _ = (32000000*32000000)*m^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  have hu : 16*t^2*(n*m) ≤ t^3*M := by
    calc
      _ ≤ 16*t^2*(2000000*t*m) := by gcongr
      _ = t^3*(32000000*m) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have hu' : t^3*M ≤ 2304*(n*m)^2 := by linarith only [hu,he]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
  calc
    _ = n^3*M := by ring
    _ ≤ (2000000*t)^3*M := by gcongr
    _ = 2000000^3*(t^3*M) := by ring
    _ ≤ 2000000^3*(2304*(n*m)^2) := Nat.mul_le_mul_left _ hu'
    _ = _ := by unfold crossCost;ring

theorem Cross.rich_visible (h : Cross X Y D') (hn : 0 < Y.card) (hy : Y.card ≤ X.card)
    (hv : X.card ≤ 4*(visible X Y).card) : X.card*Y.card ≤ crossCost*D'.card^2 := by
  have hh := Nat.mul_le_mul_left ((threshold Y)^3) hv
  have h₃ := h.bundle_rich
  apply rich_algebra (t:=threshold Y) _ hn hy
  · linarith only [hh,h₃]
  unfold threshold
  omega

end Directions.BandGap.Lift.Angles
