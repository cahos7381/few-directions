/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTenVieta

/-!
# Weighted diagonal moments for a chord graph without a torsion diameter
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

open _root_.Directions.Chord Polar
variable {m : ℕ} {p q r s t : ℂ} {σ : ℂ ≃+* ℂ}

theorem weighted_moment (d : Plane m p (σ p) (σ (conj p))) (hs : Sign s)
    (hσ : ∀ x∈roots (2*m), σ x=x^(m+2)) (hc : diagonal m p s=4) :
    Moment σ s p (conj p) := by
  let U := sector m p s s
  let V := U.filter fun x => partner p x=x
  let F := chord p
  let G := ray (σ p) (σ (conj p))
  have hv : V ⊆ U := filter_subset ..
  have hf (x) (hx : x∈U) : F.Holds x (partner p x) := d.holds x (mem_cell.mp hx).1
  have hg (x) (hx : x∈U) : (G.scale s s).Holds (x^2) ((partner p x)^2) := d.transformed hx
  have ht (x) (hx : x∈U) : σ x=s*x^2 := by
    rw [hσ x (d.hx _ (mem_cell.mp hx).1),pow_add,(show x^m=s from (mem_cell.mp hx).2.1)]
  obtain ⟨x,hx,y,hy,z,hz,w,hw,he⟩ := weighted_list (quartic F (G.scale s s))
    (quartic_nonzero d.proper d.mixed (scale_proper d.moved hs.ne hs.ne))
    (quartic_degree ..) hv (fun x hx => quartic_root (hf x hx) (hg x hx)) (by
      intro x hx
      obtain ⟨hx,hfix⟩ := mem_filter.mp hx
      have h := hf x hx
      have h' := hg x hx
      rw [hfix] at h h'
      exact quartic_fixed h h') hc
  have hn := ((diagonal_product d hs).2 hc).1
  have hl : head F G s s=lead s (conj p) (σ (conj p)) := by
    unfold F G chord lead head ray
    rcases hs with rfl|rfl <;> simp
    ring
  rw [quartic_head,hl] at he
  change head F G s s ≠ 0 at hn
  exact moment_equation hs (ht x hx) (ht y hy) (ht z hz) (ht w hw) (hl ▸ hn) he

namespace Ready
variable (d : Ready m p)
include d

theorem pos : 0<m := positive d.odd
theorem twice : 0<2*m := Nat.mul_pos (by decide) d.pos
theorem proper : (chord p).Proper := pole_proper d.regular
theorem mixed : (chord p).Mixed := pole_mixed d.nonzero

theorem sector_eq (ha : AxisFree (chord p)) (s r : ℂ) :
    squareCell m (chord p) s r=sector m p s r := by
  have he : dom (chord p) (2*m)=hits (2*m) p := by
    ext a
    rw [dom,mem_filter,mem_hits]
    constructor
    · rintro ⟨h,b,hb,he⟩
      have hh := ray_holds (roots_unit d.twice h) d.regular
      have he' := d.proper.unique hh he
      refine ⟨h,he'.symm ▸ hb,fun h' => ?_⟩
      have hu : b= -a := he'.symm.trans h'
      apply ha _ d.twice a b ((mem_roots d.twice).mp h) ((mem_roots d.twice).mp hb) he
      rw [hu,neg_neg]
      rw [hu] at he
      exact ray_symm he
    rintro ⟨h,hb,-⟩
    exact ⟨h,_,hb,ray_holds (roots_unit d.twice h) d.regular⟩
  ext a
  rw [squareCell,sector,mem_cell,mem_cell,he]
  apply and_congr_right
  intro h
  rw [value_eq d.proper (ray_holds (roots_unit d.twice (mem_hits.mp h).1) d.regular)]

theorem plane (hs : ∀ x∈roots (2*m), σ x=x^(m+2)) :
    Plane m p (σ p) (σ (conj p)) := by
  have h : shade σ (chord p)=ray (σ p) (σ (conj p)) := by simp [shade,chord,ray]
  have hd := hit_sample d.twice d.nonzero d.regular
  refine ⟨hd,d.odd,h ▸ shade_proper σ d.proper,fun x hx => ?_⟩
  rw [←h,←hs _ (hd.hx _ hx),←hs _ (hd.hy _ hx)]
  exact shade_holds σ (hd.holds x hx)

theorem full (ha : AxisFree (chord p)) (hs : ∀ x∈roots (2*m), σ x=x^(m+2))
    (hc : 8<(dom (chord p) (2*m)).card)
    (hl : (squareCell m (chord p) (-1) 1).card≠2) :
    diagonal m p 1=4 ∧ diagonal m p (-1)=4 := by
  have q := d.plane hs
  obtain ⟨G,g⟩ := (graph_sample (h:=2*m) d.proper d.mixed).chart d.odd (by omega)
  have ht := six_max g (Or.inl rfl : Sign 1) (ha _ d.twice)
  have he := cut d.pos g.hy
  have hu := g.split 1
  have hv := g.split (-1)
  have hw : (squareCell m (chord p) 1 (-1)).card ≤
      (squareCell m (chord p) (-1) 1).card := by
    rw [d.sector_eq ha,d.sector_eq ha]
    exact swap_sector q d.regular 1 (-1)
  have h₁ := d.card
  have h₃ : 3≤(sector m p (-1) (-1)).card := by
    rw [←d.sector_eq ha]
    unfold squareCell at *
    omega
  have h₄ := (diagonal_product q (Or.inr rfl : Sign (-1))).1
  have h₅ : 3≤diagonal m p (-1) := h₃.trans (Nat.le_add_right ..)
  obtain ⟨k,hk⟩ := diagonal_even d.pos d.regular (-1)
  rw [d.sector_eq ha] at h₁
  exact ⟨((diagonal_product q (Or.inl rfl : Sign 1)).1).antisymm (h₁.ge.trans (Nat.le_add_right ..)),
    by omega⟩

theorem principal_prod (ha : AxisFree (chord p)) (hs : ∀ x∈roots (2*m), σ x=x^(m+2)) :
    σ p-p^2=σ (conj p)-(conj p)^2 := by
  let U := sector m p 1 1
  have hu : U.card=4 := (congrArg Finset.card (d.sector_eq ha _ _).symm).trans d.card
  have q := d.plane hs
  have he := (full_product (x:=id) (y:=partner p) Function.injective_id.injOn hu
    (scale_proper q.moved (one_ne_zero : (1:ℂ)≠0) one_ne_zero) d.proper d.mixed
    (fun _ hx => q.holds _ (mem_cell.mp hx).1) (fun _ hx => q.transformed hx)).2
  have hprod : ∏ x∈U,x=1 := by unfold U;rw [←d.sector_eq ha,d.prod]
  simp only [id_eq,chord,ray,Form.scale,hprod] at he
  linear_combination he

theorem secondary_prod (ha : AxisFree (chord p)) (hs : ∀ x∈roots (2*m), σ x=x^(m+2))
    (hc : 8<(dom (chord p) (2*m)).card)
    (hl : (squareCell m (chord p) (-1) 1).card≠2) :
    ∃ k : ℂ,k^m=1 ∧ σ p+p^2=k*(σ (conj p)+(conj p)^2) := by
  obtain ⟨_,k,hk,he⟩ := (diagonal_product (d.plane hs) (Or.inr rfl : Sign (-1))).2
    (d.full ha hs hc hl).2
  refine ⟨k,hk,?_⟩
  simp only [foot,head,ray] at he
  linear_combination he

end Ready
end Ten
end Panel
end Fu

end Directions.BandGap.Lift
