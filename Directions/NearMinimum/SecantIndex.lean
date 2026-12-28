module

public import Directions.NearMinimum.SecantClasses

/-!
# A table of at most 24 arithmetic tests for the single-pole classes

The index consists of the number of holes, the number of missing
near diameter endpoints, and the number of missing near lateral
endpoints. At prescribed n,k it determines the order and the step.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Solo

open Twin

abbrev Index := ℕ × ℕ × ℕ

def order (n : ℕ) (t : Index) := n+t.1-1
def stride (k : ℕ) (t : Index) := k+t.2.1+t.2.2+1

def axNum (h r : ℕ) := if Even h ∧ Even r then 1 else 0
def sideNum (h r : ℕ) := if h = 4*r ∧ 3 ∣ h then 2 else 0

def Eligible (n k : ℕ) (t : Index) : Prop :=
  let h := order n t
  let r := stride k t
  40 < h ∧ 2*r < h ∧ t.1 = Short.defect h r ∧
    t.2.1 ≤ axNum h r ∧ t.2.2 ≤ sideNum h r

instance (n k : ℕ) (t : Index) : Decidable (Eligible n k t) := by
  unfold Eligible;infer_instance

def indices (n k : ℕ) : Finset Index :=
  ((range 4) ×ˢ ((range 2) ×ˢ (range 3))).filter (Eligible n k)

variable {n k h r : ℕ} {D E : Finset ℂ} {t w : Index}

theorem eligible_mem : t ∈ indices n k ↔ Eligible n k t := by
  rw [indices,mem_filter,mem_product,mem_product,mem_range,mem_range,mem_range]
  apply and_iff_right_of_imp
  rintro ⟨_,_,d,i,j⟩
  have hi : axNum (order n t) (stride k t) ≤ 1 := by unfold axNum;split <;> decide
  have hj : sideNum (order n t) (stride k t) ≤ 2 := by unfold sideNum;split <;> decide
  have hd := Short.defect_bound (order n t) (stride k t)
  omega

def index (h r : ℕ) (D : Finset ℂ) : Index :=
  (Short.defect h r,(D ∩ axial h (pole h r)).card,(D ∩ lateral h (pole h r)).card)

theorem Form.decode (f : Form h r D) (hn : (figure h r D).card = n)
    (hk : (innerPoints (figure h r D)).card = k) :
    order n (index h r D) = h ∧ stride k (index h r D) = r := by
  have ha := f.size_eq
  have hb := f.inner_size
  have hc := marks_size f.sub
  simp only [order,stride,index];omega

theorem Form.eligible (f : Form h r D) (hn : (figure h r D).card = n)
    (hk : (innerPoints (figure h r D)).card = k) :
    Eligible n k (index h r D) := by
  obtain ⟨he,hs⟩ := f.decode hn hk
  unfold Eligible
  dsimp only
  rw [he,hs]
  refine ⟨f.large,f.stop,rfl,?_,?_⟩
  · rw [axNum,←f.axial_card]
    exact card_le_card inter_subset_right
  rw [sideNum,←f.lateral_card]
  exact card_le_card inter_subset_right

theorem Eligible.realize (e : Eligible n k t) :
    ∃ D, Form (order n t) (stride k t) D ∧ index (order n t) (stride k t) D = t := by
  have a : Short (order n t) (stride k t) := ⟨by unfold stride;omega,e.2.1⟩
  have hi := e.2.2.2.1
  have hj := e.2.2.2.2
  rw [axNum,←a.axial_card] at hi
  rw [sideNum,←a.lateral_card] at hj
  obtain ⟨D,hd,h₁,h₂⟩ := choose_marks hi hj
  exact ⟨D,⟨a,e.1,hd⟩,Prod.ext e.2.2.1.symm (Prod.ext h₁ h₂)⟩

def models (n k : ℕ) : Set (Set (Finset ℂ)) :=
  {C | ∃ h r D, Form h r D ∧ (figure h r D).card = n ∧
    (innerPoints (figure h r D)).card = k ∧ affineClass (figure h r D) = C}

def repr (n k : ℕ) (t : Index) : Set (Finset ℂ) :=
  if e : Eligible n k t then affineClass (figure (order n t) (stride k t) e.realize.choose)
  else ∅

theorem Eligible.repr_spec (e : Eligible n k t) :
    ∃ D, Form (order n t) (stride k t) D ∧ index (order n t) (stride k t) D = t ∧
      affineClass (figure (order n t) (stride k t) D) = repr n k t := by
  exact ⟨e.realize.choose,e.realize.choose_spec.1,e.realize.choose_spec.2,by rw [repr,dite_eq_left e]⟩

theorem Eligible.mem_models (e : Eligible n k t) : repr n k t ∈ models n k := by
  obtain ⟨D,f,he,hf⟩ := e.repr_spec
  have h₁ := f.size_eq
  have h₂ := f.inner_size
  have h₃ := f.large
  have hc := marks_size f.sub
  have ht := congrArg Prod.fst he
  have hu := congrArg (fun w : Index => w.2.1) he
  have hv := congrArg (fun w : Index => w.2.2) he
  simp only [index] at ht hu hv
  have hh : n + t.1 = order n t + 1 := by unfold order at *;omega
  have hr : k + t.2.1 + t.2.2 + 1 = stride k t := rfl
  exact ⟨_,_,D,f,by omega,by omega,hf⟩

theorem Form.index_eq (f : Form h r D) (g : Form h r E) :
    affineClass (figure h r D) = affineClass (figure h r E) ↔ index h r D = index h r E := by
  rw [f.count_iff g]
  simp only [index,Prod.mk.injEq,true_and]

theorem Eligible.inj (et : Eligible n k t) (ew : Eligible n k w)
    (he : repr n k t = repr n k w) : t = w := by
  obtain ⟨D,f,ht,hf⟩ := et.repr_spec
  obtain ⟨E,g,hw,hg⟩ := ew.repr_spec
  rw [←hf,←hg] at he
  obtain ⟨h₁,h₂⟩ := f.parameters g he
  rw [h₁,h₂] at f ht he
  exact ht.symm.trans (((f.index_eq g).mp he).trans hw)

theorem Form.represented (f : Form h r D) (hn : (figure h r D).card = n)
    (hk : (innerPoints (figure h r D)).card = k) :
    affineClass (figure h r D) = repr n k (index h r D) := by
  obtain ⟨E,g,he,hg⟩ := (f.eligible hn hk).repr_spec
  obtain ⟨h₁,h₂⟩ := f.decode hn hk
  rw [h₁,h₂] at g he hg
  exact ((f.index_eq g).mpr he.symm).trans hg

open scoped Classical in
def classList (n k : ℕ) := (indices n k).image (repr n k)

theorem models_eq (n k : ℕ) : models n k = ↑(classList n k) := by
  classical
  ext A
  rw [classList,mem_coe,mem_image]
  constructor
  · rintro ⟨h,r,D,f,hn,hk,rfl⟩
    exact ⟨_,eligible_mem.mpr (f.eligible hn hk),(f.represented hn hk).symm⟩
  rintro ⟨t,ht,rfl⟩
  exact (eligible_mem.mp ht).mem_models

theorem classList_card (n k : ℕ) : (classList n k).card = (indices n k).card := by
  classical
  exact card_image_of_injOn fun _ ht _ hw he => (eligible_mem.mp ht).inj (eligible_mem.mp hw) he

theorem models_sub (n k : ℕ) : models n k ⊆ multiClasses n k (2*n-4) := by
  rintro A ⟨h,r,D,f,hn,hk,rfl⟩
  have hd := f.directions
  exact ⟨_,f.general,hn,hk,by omega,rfl⟩

end Solo

end Directions
