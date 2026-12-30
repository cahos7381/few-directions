/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTwelveRelation
public import Lift30.Torsion.FuMaps

/-!
# Five odd-order images determine the output coordinate up to rotation and inversion
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
open _root_.Directions.Torsion
open scoped ComplexConjugate
namespace Panel
open Six

variable {m : ℕ} {T : Finset ℂ} {F G H : Form} {x y z : ℂ}

theorem composition_iff (hf : F.Proper) (hg : G.Proper)
    (he : (compose G (swap F)).Holds y z) : F.Holds x y ↔ G.Holds x z := by
  rw [←swap_iff]
  constructor
  · intro h
    apply mul_left_cancel₀ ((swap_proper hf).den h)
    simp only [compose,Form.Holds] at he h ⊢
    linear_combination he+(G.a*z-G.c)*h
  intro h
  have hn : G.a*z-G.c≠0 := by
    intro e
    apply hg
    unfold Form.Holds at h
    linear_combination -G.a*h+(G.a*x+G.b)*e
  apply mul_left_cancel₀ hn
  simp only [compose,Form.Holds] at he h ⊢
  linear_combination ((swap F).a*y+(swap F).b)*h-he

theorem simple_form (hf : F.Proper) (hm : ¬F.Mixed) :
    ∃ v : ℂ, ∃ b : Bool,∀ y : ℂ,y≠0 → F.Holds y (v*flip b y) := by
  unfold Form.Mixed at hm
  push Not at hm
  by_cases h : F.a≠0 ∨ F.d≠0
  · obtain ⟨hb,hc⟩ := hm h
    have ht : F.a*F.d≠0 := by simpa [Form.Proper,hb] using hf
    have ha := left_ne_zero_of_mul ht
    refine ⟨F.d/F.a,true,fun y hy => ?_⟩
    simp only [Form.Holds,flip,ite_true,hb,hc,add_zero,zero_mul,zero_add]
    field_simp
  push Not at h
  have hb : F.b≠0 := hf.top.resolve_left (not_not.mpr h.1)
  refine ⟨F.c/F.b,false,fun y hy => ?_⟩
  simp [Form.Holds,flip,h.1,h.2]
  field_simp

theorem compare_five (hm : Odd m) (hf : F.Proper) (hg : G.Proper) (hc : 4<T.card)
    (ha : ∀ x∈T, ∃ y,y^m=1 ∧ F.Holds x y)
    (hb : ∀ x∈T, ∃ z,z^m=1 ∧ G.Holds x z) : Nonempty (Relation m F G) := by
  have hh := compose_proper (swap_proper hf) hg
  have h (x) (hx : x∈T) : (value F x)^m=1 ∧ F.Holds x (value F x) := by
    obtain ⟨y,hy,he⟩ := ha x hx
    rw [value_eq hf he]
    exact ⟨hy,he⟩
  have h' (x) (hx : x∈T) : (value G x)^m=1 ∧ G.Holds x (value G x) := by
    obtain ⟨z,hz,he⟩ := hb x hx
    rw [value_eq hg he]
    exact ⟨hz,he⟩
  have hi : Set.InjOn (value F) ↑T := by
    intro x hx y hy e
    exact hf.inject (h _ hx).2 (by rw [e];exact (h _ hy).2)
  have hj : Set.InjOn (value G) ↑T := by
    intro x hx y hy e
    exact hg.inject (h' _ hx).2 (by rw [e];exact (h' _ hy).2)
  have hp := positive hm
  have he (x) (hx : x∈T) : (compose G (swap F)).Holds (value F x) (value G x) :=
    compose_holds (swap_iff.mpr (h _ hx).2) (h' _ hx).2
  have hn : ¬(compose G (swap F)).Mixed := by
    intro ht
    have hs : Sample T (value F) (value G) m (compose G (swap F)) :=
      ⟨hi,hj,fun _ hx => (mem_roots hp).mpr (h _ hx).1,fun _ hx => (mem_roots hp).mpr (h' _ hx).1,
        hh,ht,he⟩
    exact hc.not_ge (hs.odd hm)
  obtain ⟨v,b,hv⟩ := simple_form hh hn
  obtain ⟨w,hw⟩ := card_pos.mp (show 0<T.card by omega)
  have ht := hh.unique (he w hw) (hv _ (unit_ne (root_unit hp (h _ hw).1)))
  have hpow := (h' _ hw).1
  rw [ht,mul_pow,flip_pow _ (h _ hw).1,mul_one] at hpow
  refine ⟨1,v,b,one_pow _,hpow,fun x y _ hy => ?_⟩
  rw [one_mul]
  exact composition_iff hf hg (hv y hy)

end Panel
end Fu

end Directions.BandGap.Lift
