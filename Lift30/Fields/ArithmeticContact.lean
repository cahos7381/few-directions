/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticCircular
public import Lift30.Torsion.FuWeighted

/-!
# The weighted incidence bound on a rim in general position
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes Three

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase



namespace External
open Chord _root_.Directions.Polar
variable {p : ℂ} {V : Finset ℂ}

theorem old_iff (hh : 0<h) (hx : x∈Directions.roots h) :
    fan p x∈Directions.layer h (-1) ↔ x∈Fu.ends h p := by
  rw [Fu.ends,mem_filter]
  refine ⟨fun he => ⟨hx,partner_mem hh hx he⟩,?_⟩
  rintro ⟨_,he⟩
  exact mem_image.mpr ⟨_,mul_mem_roots hh hx he,(neg_one_mul _).trans
    (partner_eq (roots_unit hh hx) _)⟩

theorem swap_ends (hh : 0<h) (ho : ‖p‖≠1) (hx : x∈Fu.ends h p) :
    partner p x∈Fu.ends h p ∧ partner p (partner p x)=x := by
  obtain ⟨hx',hy⟩ := mem_filter.mp hx
  have he := (through_partner (roots_unit hh hx') ho).swap.partner_eq (roots_unit hh hy) ho
  exact ⟨mem_filter.mpr ⟨hy,by rwa [he]⟩,he⟩

theorem contact_charge (hg : General P) (hs : A⊆P) (hp : p∈P) (ho : ‖p‖≠1)
    (hu : UnitSet A) (hv : ∀ x∈V, partner p x∈V ∧ partner p (partner p x)=x) :
    2*(A∩V).card≤Fu.weight p V := by
  let U := A∩V
  let T := U.filter fun x => ¬partner p x=x
  have ht : T⊆U := filter_subset ..
  have hV : U⊆V := inter_subset_right
  have hi : Set.InjOn (partner p) (T:Set ℂ) := by
    intro x hx y hy e
    exact (hv x (hV (ht hx))).2.symm.trans
      ((congrArg (partner p) e).trans (hv y (hV (ht hy))).2)
  have he : T.image (partner p)⊆V\U := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hn⟩ := mem_filter.mp hx
    obtain ⟨ha,hv'⟩ := mem_inter.mp hx
    have hn' := partner_missing hg hs hp (fun hm => ho (hu _ hm)) hu ha hn
    exact mem_sdiff.mpr ⟨(hv _ hv').1,fun h => hn' (mem_inter.mp h).1⟩
  have hc := card_le_card he
  rw [card_image_of_injOn hi] at hc
  have := card_sdiff_add_card_eq_card hV
  have := card_le_card (filter_subset_filter (fun x => partner p x=x) hV)
  have := card_filter_add_card_filter_not (s:=U) (fun x => partner p x=x)
  change 2*U.card≤V.card+(V.filter fun x => partner p x=x).card
  unfold T at hc
  omega

theorem seven (hg : General P) (hs : A⊆P) (hp : p∈P) (hp₀ : p≠0) (ho : ‖p‖≠1)
    (hh : 0<h) (ha : A⊆Directions.roots h) : (A∩Fu.ends h p).card≤7 := by
  have := contact_charge hg hs hp ho (fun _ hx => roots_unit hh (ha hx))
    (fun _ hx => swap_ends hh ho hx)
  have := Fu.weighted_all hh hp₀ ho
  omega

theorem six (hg : General P) (hs : A⊆P) (hp : p∈P) (hn : -p∈P) (hp₀ : p≠0) (ho : ‖p‖≠1)
    (hh : 0<h) (ha : A⊆Directions.roots h) : (A∩Fu.ends h p).card≤6 := by
  have hc : A∩Fu.ends h p⊆A∩hits h p := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_inter.mp hx
    obtain ⟨hr,hm⟩ := mem_filter.mp he
    refine mem_inter.mpr ⟨hx,mem_hits.mpr ⟨hr,hm,?_⟩⟩
    intro e
    have hux := roots_unit hh hr
    exact axis_forbidden hg hp ho (hs hx) hux (.inr hn) hp₀
      ((eq_div_iff (by simpa using hp₀ : (starRingEnd ℂ) p≠0)).mp
        ((Fu.diameter_iff hux hp₀ ho).mp e))
  have := contact_charge hg hs hp ho (fun _ hx => roots_unit hh (ha hx))
    (fun _ hx => Fu.swap_hit hh ho hx)
  have := Fu.weighted_bound hh hp₀ ho
  have := card_le_card hc
  omega

end External

end Directions.BandGap.Lift.Drop.Gram.Window
