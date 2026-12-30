/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticWittBound

/-!
# A tangent reduces the weighted bound from six to five lines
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

theorem tangent_rotation (hh : 0<h) (hm : 0<m) (hp : p≠0) (ho : ‖p‖≠1)
    (hu : x∈hits h p) (hx : partner p x=x) (hs : ∀ y∈hits h p, y^m=x^m) :
    ∃ q : ℂ, q≠0 ∧ ‖q‖≠1 ∧ 1∈hits m q ∧ partner q 1=1 ∧
      Fu.weight p (hits h p) ≤ Fu.weight q (hits m q) := by
  have hu' := roots_unit hh (mem_hits.mp hu).1
  have hu₀ := unit_ne hu'
  let c := x⁻¹
  have hc : ‖c‖ = 1 := by rw [show c = x⁻¹ from rfl,norm_inv,hu',inv_one]
  have hcn := unit_ne hc
  have hq : ‖c*p‖ ≠ 1 := by rw [norm_mul,hc,one_mul]; exact ho
  have hd (z : ℂ) (hz : z∈hits h p) : c*z ∈ Directions.roots m := by
    rw [mem_roots hm,mul_pow,hs _ hz,←mul_pow]
    simp [c,hu₀]
  have hr (z : ℂ) (hz : z∈hits h p) : partner (c*p) (c*z) = c * partner p z := by
    have hz' := roots_unit hh (mem_hits.mp hz).1
    exact (Solo.rotate_through hc (through_partner hz' ho)).partner_eq
      (by rw [norm_mul,hc,hz',mul_one]) hq
  have hi (z) (hz : z∈hits h p) : c*z ∈ hits m (c*p) := by
    rw [mem_hits,hr z hz]
    refine ⟨hd _ hz,hd _ (Fu.swap_hit hh ho hz).1,?_⟩
    rw [← mul_neg]
    exact fun he => (mem_hits.mp hz).2.2 (mul_left_cancel₀ hcn he)
  have hin := mul_right_injective₀ hcn
  have he : c*x=1 := inv_mul_cancel₀ hu₀
  refine ⟨c*p,mul_ne_zero hcn hp,hq,by rw [←he];exact hi _ hu,
    by rw [←he,hr x hu,hx],Nat.add_le_add (card_le_card_of_injOn _ hi hin.injOn)
    (card_le_card_of_injOn (c*·) ?_ hin.injOn)⟩
  intro z hz
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hi z hz,by rw [hr z hz,he]⟩

theorem tangent_five (hh : 0<h) (hp : p≠0) (ho : ‖p‖≠1)
    (hu : x∈hits h p) (hx : partner p x=x) : Fu.weight p (hits h p)≤10 := by
  induction h using Nat.strong_induction_on generalizing p x with
  | ind h ih =>
    rcases Nat.even_or_odd h with he|he
    · obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp he
      rcases Nat.even_or_odd m with he|he
      · by_contra! hn
        obtain ⟨t,ht⟩ := weighted_coset (by omega) he ho (by omega)
        obtain ⟨q,hq,hq',hv,hy,hle⟩ := tangent_rotation hh (show 0<m by omega) hp ho hu hx
          (fun _ hz => (ht _ hz).1.trans (ht _ hu).1.symm)
        exact hn.not_ge (hle.trans (ih m (by omega) (by omega) hq hq' hv hy))
      obtain ⟨q,hq,hq',hv,hy,hle⟩ := tangent_rotation hh hh hp ho hu hx
        (fun _ hz => ((mem_roots hh).mp (mem_hits.mp hz).1).trans
          ((mem_roots hh).mp (mem_hits.mp hu).1).symm)
      exact hle.trans (Witt.tangent_one he hh hq hq' hv hy)
    have := odd_bound he hp ho
    have := tangent_bound ho (T:=hits h p) (fun _ hx => roots_unit hh (mem_hits.mp hx).1)
    unfold Fu.weight
    omega

end External

end Directions.BandGap.Lift.Drop.Gram.Window
