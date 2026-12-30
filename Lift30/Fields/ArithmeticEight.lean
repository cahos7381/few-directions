/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticQuarter

/-!
# Four non-diametral lines when the contacts repeat an antipode or a tangent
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
theorem halve_exceptional (hm : 0 < m) (he : Even m) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1)
    (hx : exceptional (2*m) p) (hs : 8 < Fu.weight p (hits (2*m) p)) :
    ∃ q : ℂ, q ≠ 0 ∧ ‖q‖ ≠ 1 ∧ exceptional m q ∧ Fu.weight p (hits (2*m) p) ≤ Fu.weight q (hits m q) := by
  obtain ⟨t,ht⟩ := weighted_coset hm he ho hs
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (hits (2*m) p).card by
    have := tangent_bound ho (T:=hits (2*m) p) (fun _ h => roots_unit (by omega) (mem_hits.mp h).1)
    unfold Fu.weight at hs
    omega)
  have hh : 0 < 2*m := by omega
  have hu' := roots_unit hh (mem_hits.mp hu).1
  have hu₀ := unit_ne hu'
  let c := u⁻¹
  have hc : ‖c‖ = 1 := by rw [show c = u⁻¹ from rfl,norm_inv,hu',inv_one]
  have hcn := unit_ne hc
  have hq : ‖c*p‖ ≠ 1 := by rw [norm_mul,hc,one_mul]; exact ho
  have hd (x : ℂ) (hx : x^m = t) : c*x ∈ roots m := by
    rw [mem_roots hm,mul_pow,hx,←(ht u hu).1,←mul_pow]
    simp [c,hu₀]
  have hr (x : ℂ) (hx : x ∈ hits (2*m) p) : partner (c*p) (c*x) = c * partner p x := by
    have hx' := roots_unit hh (mem_hits.mp hx).1
    exact (Solo.rotate_through hc (through_partner hx' ho)).partner_eq
      (by rw [norm_mul,hc,hx',mul_one]) hq
  have hi (x) (hx : x ∈ hits (2*m) p) : c*x ∈ hits m (c*p) := by
    rw [mem_hits,hr x hx]
    refine ⟨hd x (ht x hx).1,hd _ (ht x hx).2,?_⟩
    rw [← mul_neg]
    exact fun he => (mem_hits.mp hx).2.2 (mul_left_cancel₀ hcn he)
  have hin := mul_right_injective₀ hcn
  refine ⟨c*p,mul_ne_zero hcn hp,hq,?_,Nat.add_le_add (card_le_card_of_injOn _ hi hin.injOn)
    (card_le_card_of_injOn (c*·) ?_ hin.injOn)⟩
  · rcases hx with ⟨x,hx,hx'⟩|⟨x,hx,y,hy,hn,hu,hv⟩
    · exact Or.inl ⟨_,hi x hx,by simpa only [mul_neg] using hi (-x) hx'⟩
    exact Or.inr ⟨_,hi x hx,_,hi y hy,hin.ne hn,by rw [hr x hx,hu],by rw [hr y hy,hv]⟩
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hi x hx,by rw [hr x hx,he]⟩


theorem exceptional_bound (hh : 0<h) (hp : p≠0) (ho : ‖p‖≠1)
    (ha : exceptional h p) : Fu.weight p (hits h p)≤8 := by
  induction h using Nat.strong_induction_on generalizing p with
  | ind h ih =>
    rcases Nat.even_or_odd h with he|he
    · obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp he
      rcases Nat.even_or_odd m with he|he
      · by_contra! hs
        obtain ⟨q,hq,hq',ha',hle⟩ := halve_exceptional (by omega) he hp ho ha hs
        exact hs.not_ge (hle.trans (ih m (by omega) (by omega) hq hq' ha'))
      exact (exceptional_odd he hh ho ha).trans (by decide)
    have := odd_bound he hp ho
    have := tangent_bound ho (T:=hits h p) (fun _ hx => roots_unit hh (mem_hits.mp hx).1)
    unfold Fu.weight
    omega

theorem antipodal_bound (hh : 0<h) (hp : p≠0) (ho : ‖p‖≠1)
    (hx : x∈hits h p) (hx' : -x∈hits h p) : Fu.weight p (hits h p)≤8 :=
  exceptional_bound hh hp ho (.inl ⟨x,hx,hx'⟩)

theorem two_tangent_bound (hh : 0<h) (hp : p≠0) (ho : ‖p‖≠1)
    (hx : x∈hits h p) (hy : y∈hits h p) (hn : x≠y) (hu : partner p x=x)
    (hv : partner p y=y) : Fu.weight p (hits h p)≤8 :=
  exceptional_bound hh hp ho (.inr ⟨x,hx,y,hy,hn,hu,hv⟩)

end External

end Directions.BandGap.Lift.Drop.Gram.Window
