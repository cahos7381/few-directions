/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTenQuad

/-!
# A normalized sign cell with four entries gives a chord involution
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
namespace Ten

variable {m : ℕ} {F : Form} {a b c d e f g h : ℂ}

abbrev chord (p : ℂ) := ray p (conj p)

structure Ready (m : ℕ) (p : ℂ) : Prop where
  odd : Odd m
  nonzero : p ≠ 0
  regular : ‖p‖ ≠ 1
  card : (squareCell m (chord p) 1 1).card=4
  prod : ∏ x∈squareCell m (chord p) 1 1,x=1

theorem reflect_swap (hf : F.Proper) (hg : F.Mixed) (hu : Mirror F)
    (ha : F.Holds a b) (hb : F.Holds b a) (hne : a≠b) :
    ∃ p : ℂ, p≠0 ∧ ‖p‖≠1 ∧ ∀ x y,F.Holds x y ↔ (chord p).Holds x y := by
  unfold Form.Holds at ha hb
  have hc : F.c= -F.b := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination hb-ha
  have hn : F.b≠0 := by
    intro h
    exact hg.2.elim (fun h' => h' h) (fun h' => h' (by simp [hc,h]))
  obtain ⟨z,hz,hd,_,hb',_⟩ := hu
  let p := F.d/F.b
  have hp : p*F.b=F.d := div_mul_cancel₀ _ hn
  have hq : F.a= -conj p*F.b := by
    apply mul_left_cancel₀ (unit_ne hz)
    rw [←hd,←hp,map_mul,hb',hc]
    ring
  refine ⟨p,?_,?_,?_⟩
  · intro e
    rw [e,map_zero,neg_zero,zero_mul] at hq
    rw [e,zero_mul] at hp
    exact hg.1.elim (fun h => h hq) (fun h => h hp.symm)
  · intro e
    apply hf
    rw [hq,←hp,hc]
    linear_combination -F.b^2*unit_conj e
  intro x y
  rw [chord,ray_iff]
  unfold Form.Holds
  rw [hq,←hp,hc]
  constructor
  · intro h
    apply mul_left_cancel₀ hn
    linear_combination -h
  intro h
  linear_combination -F.b*h

theorem ready_of_cycle (hm : Odd m) (hf : F.Proper) (hg : F.Mixed)
    (x : Quad m a b c d) (y : Quad m e f g h) (hx : Separate a b c d)
    (ha : F.Holds a e) (hb : F.Holds b f) (hc : F.Holds c g) (hd : F.Holds d h)
    (hk : Klein a b c d e f g h) :
    ∃ p, Ready m p ∧ Nonempty (Relation (2*m) F (chord p)) := by
  have hh : 0<2*m := Nat.mul_pos (by decide) (positive hm)
  let U : Finset ℂ := {a,b,c,d}
  have hu : U.card=4 := card_eq_four.mpr
    ⟨_,_,_,_,hx.ab,hx.ac,hx.ad,hx.bc,hx.bd,hx.cd,rfl⟩
  have sub {G : Form} (hp : G.Proper) (h₁ : G.Holds a e) (h₂ : G.Holds b f)
      (h₃ : G.Holds c g) (h₄ : G.Holds d h) : U⊆squareCell m G 1 1 := by
    intro t ht
    have hs : Sign 1 := Or.inl rfl
    simp only [U,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · exact cell_entry (positive hm) hp hs hs x.left y.left h₁
    · exact cell_entry (positive hm) hp hs hs x.next y.next h₂
    · exact cell_entry (positive hm) hp hs hs x.third y.third h₃
    exact cell_entry (positive hm) hp hs hs x.last y.last h₄
  have big {G : Form} (hsub : U⊆squareCell m G 1 1) : 2<(dom G (2*m)).card := by
    have hv : U⊆dom G (2*m) := fun _ h => (mem_cell.mp (hsub h)).1
    have := card_le_card hv
    omega
  have hl := big (sub hf ha hb hc hd)
  obtain ⟨G,chart⟩ := (graph_sample hf hg).chart hm hl
  obtain ⟨v,h₁,h₂,h₃⟩ := klein_swap hg hx ha hb hc hd hk
  obtain ⟨p,hp,ho,he⟩ := reflect_swap hf hg (chart.mirrors hl).1 h₁ h₂ h₃
  have hv := sub (pole_proper ho) ((he _ _).mp ha) ((he _ _).mp hb) ((he _ _).mp hc) ((he _ _).mp hd)
  obtain ⟨_,chart'⟩ := (graph_sample (pole_proper ho) (pole_mixed hp)).chart hm (big hv)
  have eq := eq_of_subset_of_card_le hv
    ((chart'.four (Or.inl rfl : Sign 1) (Or.inl rfl : Sign 1)).trans hu.ge)
  refine ⟨p,⟨hm,hp,ho,by rw [←eq,hu],?_⟩,⟨1,1,false,one_pow _,one_pow _,?_⟩⟩
  · rw [←eq]
    simp only [U,prod_insert (show a∉({b,c,d} : Finset ℂ) by simp [hx.ab,hx.ac,hx.ad]),
      prod_insert (show b∉({c,d} : Finset ℂ) by simp [hx.bc,hx.bd]),
      prod_insert (show c∉({d} : Finset ℂ) by simp [hx.cd]),prod_singleton]
    linear_combination x.prod
  intro r t _ _
  rw [one_mul,one_mul]
  exact he r t

theorem ready_of_quad (hm : Odd m) (hf : F.Proper) (hg : F.Mixed)
    (x : Quad m a b c d) (y : Quad m e f g h)
    (hx : Separate a b c d) (hy : Separate e f g h)
    (ha : F.Holds a e) (hb : F.Holds b f) (hc : F.Holds c g) (hd : F.Holds d h) :
    ∃ p, Ready m p ∧ Nonempty (Relation (2*m) F (chord p)) := by
  obtain ⟨h₁,h₂,h₃⟩ := trace_triple hm hf x y hx hy ha hb hc hd
  rcases klein_choice hm x y h₁ h₂ h₃ with H|H
  · exact ready_of_cycle hm hf hg x y hx ha hb hc hd H
  have n {a : ℂ} (ha : a^m=1) := unit_ne (root_unit (positive hm) ha)
  obtain ⟨p,hp,⟨r⟩⟩ := ready_of_cycle hm (reciprocal_proper hf) (reciprocal_mixed hg) x y.reciprocal hx
    ((reciprocal_graph (n y.left)).mp ha) ((reciprocal_graph (n y.next)).mp hb)
    ((reciprocal_graph (n y.third)).mp hc) ((reciprocal_graph (n y.last)).mp hd) H
  exact ⟨p,hp,⟨(reverse _ F).trans r (Nat.mul_pos (by decide) (positive hm))⟩⟩

end Ten
end Panel
end Fu

end Directions.BandGap.Lift
