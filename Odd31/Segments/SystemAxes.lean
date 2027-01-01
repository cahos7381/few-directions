/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemAxisEdges

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Bipencils with arbitrary positive radii and real-ratio exponential crosses. -/

namespace System

variable {P : Finset ℂ} {x y u v a q : ℝ} {A B E : Finset ℝ} {m n : ℕ}

structure Axes (A B : Finset ℝ) (a : ℝ) : Prop where
  pos : 0 < a
  first : a ∈ A
  small : ∀ x ∈ A, a ≤ x
  second : 1 ∈ B
  unit : ∀ y ∈ B, 1 ≤ y

namespace Axes

theorem repr (h : Axes A B a) (hx : Middle A x) (hy : y ∈ B)
    (hlo : x=0 ∨ a ≤ |x|) (hi : y=1 ∨ |x|=a) :
    Represents (axesModel A B) (AxisEdge a) (code (spoke (-x/y))) := by
  have hn : x=0 → y=1 := by
    rintro rfl
    exact hi.resolve_right (by rw [abs_zero];exact h.pos.ne)
  refine ⟨_,axes_primitive h.unit hx hy hn,⟨_,_,h.unit _ hy,hlo,hi,rfl⟩,?_⟩
  have hv : (Y y-X x).im ≠ 0 := by simp [X,Y,(zero_lt_one.trans_le (h.unit _ hy)).ne']
  have he : angle (Y y-X x) = -x/y := by simp [angle,X,Y]
  rw [←he,spoke_code hv]
  rfl

theorem both (h : Axes A B a) (hx : x ∈ A) (hy : y ∈ B)
    (hi : y=1 ∨ x=a) :
    Represents (axesModel A B) (AxisEdge a) (code (spoke (x/y))) ∧
    Represents (axesModel A B) (AxisEdge a) (code (spoke (-(x/y)))) := by
  have hp := h.small _ hx
  have ha := abs_of_pos (h.pos.trans_le hp)
  have hm : Middle A x := Or.inr (Or.inl hx)
  constructor
  · simpa only [neg_neg] using h.repr hm.neg hy
      (Or.inr (by rw [abs_neg,ha];exact hp)) (by rwa [abs_neg,ha])
  simpa only [neg_div] using h.repr hm hy (Or.inr (by rwa [ha])) (by rwa [ha])

theorem system (h : Axes A B a) (hx : ∀ u ∈ A, ∀ v ∈ B, u/v ∈ E)
    (hy : ∀ t ∈ E, ∃ x ∈ A, ∃ y ∈ B, (y=1 ∨ x=a) ∧ x/y=t) :
    HasCompleteSystem (axesModel A B) := by
  have hn : (0:ℂ) ≠ X a := fun he => h.pos.ne (congrArg Complex.re he)
  have ho : (0:ℂ) ∈ axesModel A B := origin_model ..
  have ha : X a ∈ axesModel A B := X_mem _ (Or.inr (Or.inl h.first))
  obtain ⟨z,hz,he⟩ := shorten ho ha hn
  rw [horizontal hn rfl] at he
  apply of_angles hz he _ (axis_horizontal a (horizontal_line hz he)) (axis_compatible a)
  intro t ht
  rcases mem_insert.mp (axes_angles hx ht) with rfl|hu
  · simpa using h.repr (x:=0) (Or.inl rfl) h.second (Or.inl rfl) (Or.inl rfl)
  rcases mem_union.mp hu with hu|hu
  · obtain ⟨x,hx,y,hy,hh,rfl⟩ := hy _ hu
    exact (h.both hx hy hh).1
  obtain ⟨t,ht₁,rfl⟩ := mem_image.mp hu
  obtain ⟨x,hx,y,hy,hh,rfl⟩ := hy _ ht₁
  exact (h.both hx hy hh).2

end Axes

theorem pencil_system (ha : A.Nonempty) (hp : Pos A) :
    HasCompleteSystem (axesModel A {1}) := by
  let a := A.min' ha
  have he : a ∈ A := min'_mem A ha
  have hs : Axes A {1} a := ⟨hp _ he,he,fun x hx => min'_le _ _ hx,
    mem_singleton_self _,fun x hx => (mem_singleton.mp hx).ge⟩
  apply hs.system (E:=A)
  · intro u hu v hv
    rwa [mem_singleton.mp hv,div_one]
  intro x hx
  exact ⟨_,hx,1,mem_singleton_self _,Or.inl rfl,div_one _⟩

theorem powers_start (q : ℝ) (hm : 0 < m) : 1 ∈ powers q m :=
  mem_image.mpr ⟨0,mem_range.mpr hm,pow_zero _⟩

theorem powers_min (hq : 1 < q) (m : ℕ) : ∀ x ∈ powers q m, 1 ≤ x := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact one_le_pow₀ hq.le

theorem cross_system (hq : 1 < q) (hm : 0 < m) (hn : 0 < n) :
    HasCompleteSystem (axesModel (powers q m) (powers q n)) := by
  have ha : Axes (powers q m) (powers q n) 1 :=
    ⟨zero_lt_one,powers_start _ hm,powers_min hq m,powers_start _ hn,powers_min hq n⟩
  apply ha.system (E:=quotientPowers q m n) (fun _ hx _ hy => quotientPowers_mem hq hx hy)
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  have hi' := mem_range.mp hi
  have hp := (zero_lt_one.trans hq).ne'
  rcases le_total (n-1) i with he|he
  · refine ⟨_,mem_image.mpr ⟨i-(n-1),mem_range.mpr (by omega),rfl⟩,_,
      ha.second,Or.inl rfl,?_⟩
    rw [div_one,eq_div_iff (pow_ne_zero _ hp),←pow_add,Nat.sub_add_cancel he]
  refine ⟨_,ha.first,_,mem_image.mpr ⟨n-1-i,mem_range.mpr (by omega),rfl⟩,
    Or.inr rfl,?_⟩
  rw [div_eq_div_iff (pow_ne_zero _ hp) (pow_ne_zero _ hp),one_mul,←pow_add,Nat.add_sub_of_le he]

end System

variable {P : Finset ℂ}

theorem Bipencil.system (h : Bipencil P) : HasCompleteSystem P := by
  obtain ⟨F,A,ha,hp,he⟩ := h
  rw [←hasCompleteSystem_image_iff F,he]
  exact System.pencil_system ha hp

theorem ExponentialCross.system (h : ExponentialCross P) : HasCompleteSystem P := by
  obtain ⟨F,q,m,n,hq,hm,hn,he⟩ := h
  rw [←hasCompleteSystem_image_iff F,he]
  exact System.cross_system hq (by omega) (by omega)

end Directions.Critical
