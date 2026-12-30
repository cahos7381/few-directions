/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTenDiagonal

/-!
# Eight pairs in the six-point family and their full torsion count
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

open Ten

variable {m : ℕ} {ω t z x y a b c d : ℂ} {F : Form}

theorem cell_entry (hm : 0<m) (hf : F.Proper) (ha : Sign a) (hb : Sign b)
    (hx : x^m=a) (hy : y^m=b) (h : F.Holds x y) :
    x∈squareCell m F a b := by
  have hh : 0<2*m := by omega
  exact mem_cell.mpr ⟨mem_filter.mpr ⟨(mem_roots hh).mpr
    (by rw [mul_comm,pow_mul,hx,sign_square ha]),y,
    (mem_roots hh).mpr (by rw [mul_comm,pow_mul,hy,sign_square hb]),h⟩,
    hx,by rw [value_eq hf h,hy]⟩

theorem cell_pair (hm : 0<m) (hf : F.Proper) (ha : Sign a) (hb : Sign b)
    (hx : x^m=a) (hy : y^m=b) (h : F.Holds x y)
    (hc : c^m=a) (hd : d^m=b) (h' : F.Holds c d) (hne : x≠c) :
    2≤(squareCell m F a b).card := by
  rw [←card_pair hne]
  exact card_le_card (by
    intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact cell_entry hm hf ha hb hx hy h
    rw [mem_singleton.mp hu]
    exact cell_entry hm hf ha hb hc hd h')

theorem cell_total (hm : Odd m) (hf : F.Proper) (hg : F.Mixed)
    (hp : 4≤(squareCell m F 1 1).card) :
    (dom F (2*m)).card=(squareCell m F 1 1).card+(squareCell m F (-1) 1).card+
      ((squareCell m F 1 (-1)).card+(squareCell m F (-1) (-1)).card) := by
  have hs : squareCell m F 1 1 ⊆ dom F (2*m) := fun _ ha => (mem_cell.mp ha).1
  obtain ⟨G,g⟩ := (graph_sample (h:=2*m) hf hg).chart hm (by have := card_le_card hs;omega)
  unfold squareCell
  rw [g.split,g.split,cut (positive hm) g.hy]

namespace Shape
variable (s : Shape m ω t)
include s

theorem square_phase : t^2≠ω^2 ∧ t^2≠1 := by
  constructor
  · intro h
    apply s.off
    exact halve_power s.odd s.phase 3 (by rw [pow_mul,h,←pow_mul,mul_comm,pow_mul,s.third,one_pow])
  intro h
  apply s.off
  have h₁ : t=1 := by simpa using halve_power s.odd s.phase 1 h
  rw [h₁,one_pow]

theorem positive_four (he : t=ω*z) (h₉ : z^9≠1) :
    4≤(squareCell m (pole ω t) 1 1).card := by
  have h₁ : 1≠ω := (s.cube.ne_one (by decide)).symm
  have h₂ : 1≠ω*t^2 := by
    intro h
    apply s.square_phase.1
    apply mul_left_cancel₀ s.nw
    rw [←h,←pow_succ',s.third]
  have h₃ : ω≠ω*t^2 := by
    intro h
    exact s.square_phase.2 (mul_left_cancel₀ s.nw (h.symm.trans (mul_one _).symm))
  have h₄ : ω*t^2≠ω^2/t := by
    intro h
    have h₅ : t^3=ω := by
      apply mul_left_cancel₀ s.nw
      rw [pow_succ,←mul_assoc,h,div_mul_cancel₀ _ s.nt,←sq]
    rw [he,mul_pow,s.third,one_mul] at h₅
    exact h₉ (by rw [show 9=3*3 by decide,pow_mul,h₅,s.third])
  have h₅ : ω≠ω^2/t := fun h => h₂ (s.proper.inject s.point_one (by have hp:=s.point_two;rw [←h] at hp;exact hp))
  have h₆ : 1≠ω^2/t := fun h => h₃ (s.proper.inject (ray_symm s.point_one)
      (by rw [h];exact s.point_two))
  let U : Finset ℂ := {1,ω,ω*t^2,ω^2/t}
  have hu : U.card=4 := card_eq_four.mpr ⟨_,_,_,_,h₁,h₂,h₆,h₃,h₅,h₄,rfl⟩
  have hx : (ω*t^2)^m=1 := by rw [mul_pow,s.power,←pow_mul,mul_comm (2:ℕ),pow_mul,s.phase,one_pow,one_mul]
  have hy : (ω^2/t)^m=1 := by rw [div_pow,s.phase,←pow_mul,mul_comm (2:ℕ),pow_mul,s.power,one_pow,div_one]
  have ht : Sign 1 := Or.inl rfl
  rw [←hu]
  apply card_le_card
  intro a ha
  simp only [U,mem_insert,mem_singleton] at ha
  rcases ha with rfl|ha|ha|ha
  · exact cell_entry s.pos s.proper ht ht (one_pow m) s.power s.point_one
  · rw [ha];exact cell_entry s.pos s.proper ht ht s.power (one_pow m) (ray_symm s.point_one)
  · rw [ha];exact cell_entry s.pos s.proper ht ht hx hy s.point_two
  rw [ha];exact cell_entry s.pos s.proper ht ht hy hx (ray_symm s.point_two)

theorem extra_pairs :
    2≤(squareCell m (pole ω t) (-1) 1).card ∧ 2≤(squareCell m (pole ω t) 1 (-1)).card := by
  have hx : (-(ω^2*t))^m= -1 := by
    rw [s.odd.neg_pow,mul_pow,s.phase,←pow_mul,mul_comm (2:ℕ),pow_mul,s.power,one_pow,mul_one]
  have hy : (ω/t^2)^m=1 := by
    rw [div_pow,s.power,←pow_mul,mul_comm (2:ℕ),pow_mul,s.phase,one_pow,div_one]
  have hc : (-(ω/t))^m= -1 := by rw [s.odd.neg_pow,div_pow,s.power,s.phase,div_one]
  have hd : (ω*t)^m=1 := by rw [mul_pow,s.power,s.phase,mul_one]
  have hn : -(ω^2*t)≠ -(ω/t) := by
    intro h
    have h₁ := (eq_div_iff s.nt).mp (neg_injective h)
    apply s.square_phase.1
    apply mul_left_cancel₀ (pow_ne_zero 2 s.nw)
    rw [sq t,←mul_assoc,h₁,←pow_add,s.fourth]
  exact ⟨cell_pair s.pos s.proper (Or.inr rfl) (Or.inl rfl) hx hy s.point_three hc hd s.point_four hn,
    cell_pair s.pos s.proper (Or.inl rfl) (Or.inr rfl) hy hx (ray_symm s.point_three) hd hc
      (ray_symm s.point_four) (fun h => hn (s.proper.inject s.point_three (by rw [h];exact s.point_four)))⟩

theorem eight (he : t=ω*z) (h₉ : z^9≠1) : 8≤(dom (pole ω t) (2*m)).card := by
  have hp := s.positive_four he h₉
  rw [cell_total s.odd s.proper s.mixed hp]
  have hv := s.extra_pairs
  omega

theorem full_eight (he : t=ω*z) (h₉ : z^9≠1) (h₅ : z^5≠1) (h₇ : z^7≠1) :
    AxisFree (pole ω t) ∧ (torsion (pole ω t)).ncard=8 := by
  have ha := s.axis_free he h₉ h₅
  refine ⟨ha,le_antisymm ?_ ?_⟩
  · by_contra! h
    obtain ⟨k,hk,hq⟩ := ha.odd_order s.proper s.mixed s.odd (one_pow m) s.power s.point_one h
    rw [hq,Set.ncard_coe_finset] at h
    have d : Shape (m*k) ω t := ⟨s.odd.mul hk,s.cube,power_lift (dvd_mul_right _ _) s.power,
      power_lift (dvd_mul_right _ _) s.phase,s.off⟩
    exact h₇ (d.seventh_phase he ha h (d.positive_four he h₉))
  have h := Set.ncard_le_ncard (dom_subset (pole ω t) s.twopos) (torsion_finite s.proper s.mixed)
  rw [Set.ncard_coe_finset] at h
  exact (s.eight he h₉).trans h

end Shape
end Panel
end Fu

end Directions.BandGap.Lift
