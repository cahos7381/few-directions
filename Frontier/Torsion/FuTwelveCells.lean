/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTwelveReduction
public import Lift30.Torsion.FuWeights

/-!
# A six-point column and the weighted negative diagonal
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

open Polar

variable {m : ℕ} {ω t s x p : ℂ} {F G : Form} {σ : ℂ ≃+* ℂ}

theorem six_max (d : Chart (dom F (2*m)) id (value F) m F G) (ht : Sign t)
    (ha : Alone (2*m) F) :
    (halfClass (dom F (2*m)) (value F) m t).card≤6 := by
  have hh : 0<2*m := Nat.mul_pos (by decide) (positive d.odd)
  by_contra! h
  obtain ⟨x,hx,h'⟩ := seventh d ht (by have := d.seven ht;omega)
  exact (alone_iff d.proper hh).mp ha x hx h'

theorem choose_column (hm : Odd m) (hf : F.Proper) (hg : F.Mixed)
    (hc : 11≤(dom F (2*m)).card) (ha : Alone (2*m) F) :
    ∃ s t, Sign s ∧ Sign t ∧ (squareCell m F s t).card=4 ∧
      (squareCell m F (-s) t).card=2 := by
  obtain ⟨G,d⟩ := (graph_sample (h:=2*m) hf hg).chart hm (by omega)
  have hh : 0<2*m := Nat.mul_pos (by decide) (positive hm)
  have h₁ : Sign 1 := Or.inl rfl
  have h₂ : Sign (-1) := Or.inr rfl
  have he := cut (positive hm) d.hy
  obtain ⟨t,ht,h⟩ : ∃ t, Sign t ∧ (halfClass (dom F (2*m)) (value F) m t).card=6 := by
    by_cases h : (halfClass (dom F (2*m)) (value F) m 1).card=6
    · exact ⟨1,h₁,h⟩
    have := six_max d h₁ ha
    have := six_max d h₂ ha
    exact ⟨-1,h₂,by omega⟩
  have hp := d.four h₁ ht
  have hn := d.four h₂ ht
  have hv := d.split t
  unfold squareCell
  by_cases h' : (cell (dom F (2*m)) id (value F) m 1 t).card=3
  · obtain ⟨x,hx,hx'⟩ := d.triples ht h' (by omega)
    exact ((alone_iff hf hh).mp ha x hx hx').elim
  by_cases h₀ : (cell (dom F (2*m)) id (value F) m 1 t).card=4
  · exact ⟨1,t,h₁,ht,h₀,by omega⟩
  exact ⟨-1,t,h₂,ht,by omega,by rw [neg_neg];omega⟩

namespace Shape
variable (d : Shape m ω t)
include d

theorem hit_domain (ha : Alone (2*m) (pole ω t)) :
    dom (pole ω t) (2*m)=hits (2*m) (tip ω t) := by
  ext a
  rw [dom,mem_filter,mem_hits]
  constructor
  · rintro ⟨h,b,hb,he⟩
    have hh := ray_holds (roots_unit d.twopos h) d.regular
    have he' := d.proper.unique hh he
    refine ⟨h,he'.symm ▸ hb,fun h' => ?_⟩
    have hu : b= -a := he'.symm.trans h'
    apply ha a b ((mem_roots d.twopos).mp h) ((mem_roots d.twopos).mp hb) he
    rw [hu,neg_neg]
    rw [hu] at he
    exact ray_symm he
  rintro ⟨h,hb,-⟩
  exact ⟨h,_,hb,ray_holds (roots_unit d.twopos h) d.regular⟩

theorem pole_cell (ha : Alone (2*m) (pole ω t)) (s r : ℂ) :
    squareCell m (pole ω t) s r=sector m (tip ω t) s r := by
  ext a
  rw [squareCell,sector,mem_cell,mem_cell,d.hit_domain ha]
  apply and_congr_right
  intro h
  rw [value_eq d.proper (ray_holds (roots_unit d.twopos (mem_hits.mp h).1) d.regular)]

theorem plane (hs : ∀ x∈roots (2*m), σ x=x^(m+2)) :
    Plane m (tip ω t) (σ (tip ω t)) (σ (conj (tip ω t))) := by
  have h : shade σ (pole ω t)=ray (σ (tip ω t)) (σ (conj (tip ω t))) := by
    simp [shade,pole,ray]
  have hd := hit_sample d.twopos d.nonzero d.regular
  refine ⟨hd,d.odd,h ▸ shade_proper σ d.proper,fun x hx => ?_⟩
  rw [←h,←hs _ (hd.hx _ hx),←hs _ (hd.hy _ hx)]
  exact shade_holds σ (hd.holds x hx)

theorem full_diagonal (ha : Alone (2*m) (pole ω t))
    (hc : 11≤(dom (pole ω t) (2*m)).card)
    (hp : 4≤(squareCell m (pole ω t) 1 1).card)
    {a b : ℂ} (q : Plane m (tip ω t) a b) :
    diagonal m (tip ω t) (-1)=4 := by
  obtain ⟨G,g⟩ := (graph_sample (h:=2*m) d.proper d.mixed).chart d.odd (by omega)
  have h := six_max g (Or.inl rfl : Sign 1) ha
  have he := cut d.pos g.hy
  have hu := g.split 1
  have hv := g.split (-1)
  have hw : (squareCell m (pole ω t) 1 (-1)).card ≤
      (squareCell m (pole ω t) (-1) 1).card := by
    rw [d.pole_cell ha,d.pole_cell ha]
    exact swap_sector q d.regular 1 (-1)
  have h₃ : 3≤(sector m (tip ω t) (-1) (-1)).card := by
    rw [←d.pole_cell ha]
    unfold squareCell at *
    omega
  have h₄ := (diagonal_product q (Or.inr rfl : Sign (-1))).1
  have h₅ : 3≤diagonal m (tip ω t) (-1) := h₃.trans (Nat.le_add_right ..)
  obtain ⟨k,hk⟩ := diagonal_even d.pos d.regular (-1)
  omega

end Shape
end Panel
end Fu

end Directions.BandGap.Lift
