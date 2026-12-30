/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfObstruction
public import Lift30.Pencils.Wheel

/-!
# Examples at the five-halves threshold with arbitrary even-order polygons
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
open LinearBound

variable {h d k B₀ B₁ : ℕ} {p z : ℂ}

/-- The same two-layer example with and without the origin. The parameter
d counts old fan vertices. -/
structure Example (P : Finset ℂ) (h d B₀ B₁ : ℕ) : Prop where
  without : P.card=2*h+2
  withCentre : (insert 0 P).card=2*h+3
  cap : LineBound P B₀
  capCentre : LineBound (insert 0 P) B₁
  count : (lines P).card+d=5*h
  countCentre : (lines (insert 0 P)).card+d=5*h
  obstruction : Obstruction P
  obstructionCentre : Obstruction (insert 0 P)

theorem full_of_seven (hb : 8 ≤ h) (he : Even h) (hz : IsPrimitiveRoot z (7*h)) :
    Full h z ∧ z∈roots (7*h) ∧ z^(3*h)≠1 := by
  have hh : 0<7*h := by omega
  have hu := (mem_roots hh).mpr hz.pow_eq_one
  refine ⟨⟨hb,he,roots_unit hh hu,?_⟩,hu,hz.pow_ne_one_of_pos_of_lt (by omega) (by omega)⟩
  rw [←pow_mul]
  exact hz.pow_ne_one_of_pos_of_lt (by omega) (by omega)

theorem Full.example (f : Full h z) (v : Wheel.Valid h p) (hz : z^(3*h)≠1)
    (hd : (Wheel.ends h p).card=d)
    (he : (lines (figure h z p)).card+(Wheel.ends h p).card=5*h)
    (h₀ : LineBound (Trim.figure (pair h z) p) B₀) (h₁ : LineBound (figure h z p) B₁) :
    Example (Trim.figure (pair h z) p) h d B₀ B₁ := by
  have hn : (Trim.figure (pair h z) p).card=2*h+2 := by
    rw [Trim.size f.unit v.nz v.off,f.size]
  have hs : pair h z ⊆ Trim.figure (pair h z) p :=
    (subset_insert _ _).trans (subset_insert _ _)
  have ht : Trim.figure (pair h z) p ⊆ figure h z p := subset_insert ..
  have hu : SymmetricAtZero (Trim.figure (pair h z) p) := by
    intro x hx
    rw [Trim.mem] at hx ⊢
    rcases hx with rfl|rfl|hx
    · right;left;exact neg_neg _
    · exact Or.inl rfl
    exact Or.inr (Or.inr (f.symmetric _ hx))
  rw [hd] at he
  refine ⟨hn,f.total v,h₀,h₁,?_,he,f.obstruction v hz hs ht hn.ge,
    f.obstruction v hz (hs.trans ht) (Subset.refl _) (hn.ge.trans (card_le_card ht))⟩
  rwa [figure,card_lines,CapSharp.center_codes hu (f.nonzero v),←card_lines] at he

theorem example_seven (hk : 0<k) : ∃ P, Example P (30*k) 14 4 5 := by
  have hu : IsPrimitiveRoot (Apex.edge 30) 30 := Apex.edge_root (by decide)
  have v := Wheel.Seven.valid hu hk
  have hz : IsPrimitiveRoot (Apex.edge (7*(30*k))) (7*(30*k)) := Apex.edge_root (by omega)
  obtain ⟨f,hm,hn⟩ := full_of_seven v.big v.even hz
  have he := f.total_count v (by omega : 0<7*(30*k)) (dvd_mul_left ..) hm
    (by rw [show 7*(30*k)=30*(7*k) by omega,Wheel.Seven.exact_ends Wheel.ceiling hu (by omega),
          Wheel.Seven.exact_ends Wheel.ceiling hu hk])
  exact ⟨_,f.example v hn (Wheel.Seven.exact_ends Wheel.ceiling hu hk) he
    (((LineBound.of_general f.unit.general).insert_point _).insert_point _) (f.five _)⟩

theorem example_six (ho : Odd k) : ∃ P, Example P (30*k) 12 3 3 := by
  have hk := ho.pos
  have hl : Odd (7*k) := (by decide : Odd 7).mul ho
  have hu : IsPrimitiveRoot (Apex.edge 30) 30 := Apex.edge_root (by decide)
  have v := Wheel.Six.valid hu hk
  have hz : IsPrimitiveRoot (Apex.edge (7*(30*k))) (7*(30*k)) := Apex.edge_root (by omega)
  obtain ⟨f,hm,hn⟩ := full_of_seven v.big v.even hz
  have he := f.total_count v (by omega : 0<7*(30*k)) (dvd_mul_left ..) hm
    (by rw [show 7*(30*k)=30*(7*k) by omega,Wheel.Six.exact_ends Wheel.ceiling hu hl.pos hl,
          Wheel.Six.exact_ends Wheel.ceiling hu hk ho])
  have hb := Wheel.Six.three hu hl
  rw [show 30*(7*k)=7*(30*k) by omega] at hb
  have hb' := hb.mono (f.subset (by omega : 0<7*(30*k)) (dvd_mul_left ..) hm)
  exact ⟨_,f.example v hn (Wheel.Six.exact_ends Wheel.ceiling hu hk ho) he
    (hb'.mono (subset_insert ..)) hb'⟩

open Literal

theorem obstruction_five (N : ℕ) : ∃ P : Finset ℂ, N ≤ P.card ∧ LineBound P 5 ∧
    2*(slopes P).card+43=5*P.card ∧ Obstruction P := by
  obtain ⟨P,q⟩ := example_seven (show 0<N+1 by omega)
  refine ⟨insert 0 P,by rw [q.withCentre];omega,q.capCentre,?_,q.obstructionCentre⟩
  rw [card_slopes,q.withCentre]
  have := q.countCentre
  omega

theorem obstruction_three (N : ℕ) : ∃ P : Finset ℂ, N ≤ P.card ∧ LineBound P 3 ∧
    2*(slopes P).card+39=5*P.card ∧ Obstruction P := by
  obtain ⟨P,q⟩ := example_six (show Odd (2*N+1) from ⟨N,rfl⟩)
  refine ⟨insert 0 P,by rw [q.withCentre];omega,q.capCentre,?_,q.obstructionCentre⟩
  rw [card_slopes,q.withCentre]
  have := q.countCentre
  omega

end HalfFan

end Directions.BandGap.Lift

