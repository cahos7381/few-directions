module

public import Directions.Conic.GateMatch

/-!
# Adjacent slopes become exposed extreme labels
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


theorem face_label (hP : Regular P) (F : PlaneMap) (ha : At P i a) (hb : At P (i+1) b) :
    Facing (products (P.image F)) (label F a) (label F b) := by
  have hab := ha.less hb (by omega)
  have hd : det (vec F a) (vec F b)≠0 :=
    fun he => hab.ne (Turn.injective F ((code_eq_iff_det (vec_ne F a) (vec_ne F b)).mpr he))
  rw [vec_det] at hd
  refine ⟨_,(mul_ne_zero_iff.mp hd).2,?_⟩
  intro z hz hs ht
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  obtain ⟨j,d,hc,rfl⟩ := represented hP hw
  apply chart_order F hab
  exact ha.outer hb hc (fun h => hs (by rw [h];rfl)) (fun h => ht (by rw [h];rfl))

theorem at_label (hP : Regular P) (hu : UnitSet (P.image F)) (ha : At P i a) :
    (label F a : ℂ)∈products (P.image F) := by
  obtain ⟨x,y,h,rfl⟩ := ha
  have hx := mem_image_of_mem F h.fst
  have hy := mem_image_of_mem F h.snd
  exact (mem_products hu).mpr ⟨_,hx,_,hy,fun e => h.ne (F.injective e),
    (product_label hP h.fst h.snd h.ne (hu _ hx) (hu _ hy)).symm⟩

def Attained (A : Finset ℂ) (k : ℕ) :=
  ∃ (P : Finset ℂ) (F : PlaneMap) (i : ℕ), P.image F=A ∧ Set.InjOn Complex.re ↑P ∧
    vacancies P i=k

def Certificate (A : Finset ℂ) (k : ℕ) :=
  ∃ s∈products A, ∃ t∈products A, s≠t ∧ Facing (products A) s t ∧
    tally A s+tally A t+k=2*A.card

theorem Attained.extract (h : Attained A k) (hu : UnitSet A) (hk : k<A.card) :
    Certificate A k := by
  obtain ⟨P,F,i,rfl,hs,rfl⟩ := h
  rw [card_image_of_injective _ F.injective] at hk
  have he : OnEllipse P := ⟨F,fun _ hx => hu _ (mem_image_of_mem _ hx)⟩
  have hP : Regular P := ⟨he.general,hs⟩
  unfold vacancies at hk
  obtain ⟨a,ha⟩ := exists_at (P:=P) (i:=i) (by omega)
  obtain ⟨b,hb⟩ := exists_at (P:=P) (i:=i+1) (by omega)
  refine ⟨_,at_label hP hu ha,_,at_label hP hu hb,
    fun h => (ha.less hb (by omega)).ne (label_inj F (Units.ext h)),face_label hP F ha hb,?_⟩
  have := tally_label hP hu ha
  have := tally_label hP hu hb
  rw [vacancies,card_image_of_injective _ F.injective]
  omega

end Turn.Shapes

end Directions
