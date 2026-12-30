/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTwelveTip

/-!
# Reduction of the surviving column to an involution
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

variable {m : ℕ} {U : Finset ℂ} {e f ω x a : ℂ} {F : Form}

abbrev squareCell (m : ℕ) (F : Form) (s t : ℂ) :=
  cell (dom F (2*m)) id (value F) m s t

theorem Column.shape (d : Column m F U e f) (hw : IsPrimitiveRoot ω 3)
    (hp : ω^m=1) (hx : x^m=1) (ht : typeIII U (duo e f) ω x) :
    Shape m ω (x^2) := by
  refine ⟨d.odd,hw,hp,by rw [←pow_mul,mul_comm,pow_mul,hx,one_pow],fun h => ?_⟩
  have h₁ := halve_power d.odd hx 3 (by rw [pow_mul];exact h)
  have h₂ : (ω^2)^3=1 := by rw [←pow_mul,mul_comm (2:ℕ),pow_mul,hw.pow_eq_one,one_pow]
  exact d.noncube ht.1 (by rw [div_pow,hw.pow_eq_one,h₁,div_one])
    (by rw [div_pow,h₂,h₁,div_one]) (by rw [h₁,mul_one,h₂]) (by rw [h₁,div_one,one_pow])

theorem plus_images (s : Shape m ω (x^2)) (hx : x^m=1)
    (ht : typeIII U (duo e f) ω x) (a : ℂ) (ha : a∈U) :
    ∃ y, y^m=1 ∧ (pole ω (x^2)).Holds (x/ω*a) y := by
  have hn := unit_ne (root_unit s.pos hx)
  have hw := s.nw
  change a∈U.val at ha
  rw [ht.1,quad_mem] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · rw [show x/ω*(ω/x)=1 by field_simp]
    exact ⟨ω,s.power,s.point_one⟩
  · rw [show x/ω*(ω^2/x)=ω by field_simp]
    exact ⟨1,one_pow _,ray_symm s.point_one⟩
  · rw [show x/ω*(ω^2*x^3)=ω*(x^2)^2 by field_simp]
    exact ⟨_,by rw [div_pow,←pow_mul,mul_comm (2:ℕ) m,pow_mul,s.power,s.phase,one_pow,div_one],
      s.point_two⟩
  rw [show x/ω*(1/x^3)=ω^2/x^2 by field_simp;linear_combination -s.third]
  exact ⟨_,by rw [mul_pow,←pow_mul (x^2),mul_comm (2:ℕ) m,pow_mul,s.power,s.phase,one_pow,mul_one],
    ray_symm s.point_two⟩

theorem minus_image (s : Shape m ω (x^2)) (hx : x^m=1) (ht : typeIII U (duo e f) ω x) :
    ∃ y, y^m=1 ∧ (pole ω (x^2)).Holds (x/ω*(-e)) y := by
  have hn := unit_ne (root_unit s.pos hx)
  have hw := s.nw
  have h : e∈duo x (ω^2/x^3) := by rw [←ht.2];simp [duo]
  simp only [duo,Multiset.mem_cons,Multiset.notMem_zero,or_false] at h
  rcases h with rfl|rfl
  · rw [show e/ω*(-e)= -(ω^2*e^2) by field_simp;linear_combination s.third]
    exact ⟨_,by rw [div_pow,←pow_mul (e^2),mul_comm (2:ℕ) m,pow_mul,s.power,s.phase,one_pow,div_one],
      s.point_three⟩
  rw [show x/ω*(-(ω^2/x^3))= -(ω/x^2) by field_simp]
  exact ⟨_,by rw [mul_pow,s.power,s.phase,mul_one],s.point_four⟩

theorem Column.relation (d : Column m F U e f) (s : Shape m ω (x^2)) (hx : x^m=1)
    (ht : typeIII U (duo e f) ω x) : Nonempty (Relation (2*m) F (pole ω (x^2))) := by
  have hn : -e∉U := fun h => never_neg (d.roots _ h) d.left d.odd rfl
  have hc : 4<(insert (-e) U).card := by rw [card_insert_of_notMem hn,d.card];decide
  have hu : (x/ω)^m=1 := by rw [div_pow,hx,s.power,div_one]
  have hp := scale_proper s.proper (unit_ne (root_unit s.pos hu)) one_ne_zero
  obtain ⟨r⟩ := compare_five d.odd d.proper hp hc (by
    intro a ha
    rcases mem_insert.mp ha with rfl|h
    · exact d.extra e (Or.inl rfl)
    exact d.graph a h) (by
    intro a ha
    simp only [Form.scale_iff,one_mul]
    rcases mem_insert.mp ha with rfl|h
    · exact minus_image s hx ht
    exact plus_images s hx ht a h)
  let q := Relation.scale (F:=pole ω (x^2)) s.pos hu (one_pow m)
  exact ⟨(r.trans (q.symm d.pos) d.pos).lift (dvd_mul_left m 2)⟩

theorem Column.positive (d : Column m F U e f) (s : Shape m ω (x^2)) (hx : x^m=1)
    (ht : typeIII U (duo e f) ω x) :
    4≤(squareCell m (pole ω (x^2)) 1 1).card := by
  have hu : (x/ω)^m=1 := by rw [div_pow,hx,s.power,div_one]
  rw [←d.card]
  refine card_le_card_of_injOn (x/ω*·) ?_ (mul_right_injective₀ (unit_ne (root_unit s.pos hu))).injOn
  intro a ha
  obtain ⟨y,hy,h⟩ := plus_images s hx ht a ha
  have hv : (x/ω*a)^m=1 := by rw [mul_pow,hu,d.roots a ha,mul_one]
  exact mem_cell.mpr ⟨mem_filter.mpr ⟨(mem_roots s.twopos).mpr (doubled_root hv),
    y,(mem_roots s.twopos).mpr (doubled_root hy),h⟩,hv,by rw [value_eq s.proper h,hy]⟩

theorem Column.reduce (d : Column m F U e f) :
    ∃ ω x, Shape m ω (x^2) ∧ x^m=1 ∧ Nonempty (Relation (2*m) F (pole ω (x^2))) ∧
      4≤(squareCell m (pole ω (x^2)) 1 1).card := by
  obtain ⟨ω,x,hw,hp,hx,ht⟩ := d.survivor
  have s := d.shape hw hp hx ht
  exact ⟨ω,x,s,hx,d.relation s hx ht,d.positive s hx ht⟩

end Panel
end Fu

end Directions.BandGap.Lift
