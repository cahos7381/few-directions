/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.CGWulff

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Compression of reciprocal powers by a bounded system of integer words. -/

namespace ComplexGap

namespace Shape

open Wulff
open scoped Topology

open Algebraic

variable {D r n h c : ℕ} {β : ℝ} {q : Fin D → ℂˣ} {v : Fin r → ℂ}
  {S : Finset Chart} {x a : ℂ} {P E : Finset ℂ}

def size (q : Fin D → ℂˣ) (n : ℕ) : ℝ := (levels q n).card

theorem size_pos (q : Fin D → ℂˣ) (n : ℕ) : 0<size q n := by
  unfold size
  exact_mod_cast card_pos.mpr (show (levels q n).Nonempty from ⟨_,Wulff.one q n⟩)

theorem size_mono (q : Fin D → ℂˣ) : Monotone (size q) := by
  apply monotone_nat_of_le_succ
  intro i
  exact Nat.cast_le.mpr (card_le_card (incl q i))

structure Cover (q : Fin D → ℂˣ) (β : ℝ) where
  nonneg : 0≤β
  offset : ℕ
  width : ℕ
  pos : 1≤width
  supply : ∀ n : ℕ, ∃ E : Finset ℂ, (E.card:ℝ) ≤ β*size q (n+offset) ∧
    ∀ t∈levels q n, Word E (1/t) width

def trivial (q : Fin D → ℂˣ) : Cover q 1 where
  nonneg := zero_le_one
  offset := 0
  width := 1
  pos := le_rfl
  supply n := by
    refine ⟨(levels q n).image (1/·),?_,fun t ht => Word.atom (mem_image_of_mem _ ht)⟩
    rw [one_mul,add_zero]
    exact Nat.cast_le.mpr card_image_le

theorem subst_words (hx : Word P x h) (hs : ∀ p∈P,Word E (a*p) c) :
    Word E (a*x) (h*c) := by
  induction hx with
  | atom hy => rw [one_mul];exact hs _ hy
  | zero => rw [mul_zero,zero_mul];exact Word.zero
  | add _ _ hi hj => rw [add_mul,mul_add];exact hi.add hj
  | neg _ hi => rw [mul_neg];exact hi.neg
  | weaken _ he hi => exact hi.weaken (Nat.mul_le_mul_right _ he)

def letters (v : Fin r → ℂ) (E : Finset ℂ) :=
  (univ ×ˢ E).image fun p => v p.1*p.2

theorem scaled (v : Fin r → ℂ) (i : Fin r) (hx : Word E x c) :
    Word (letters v E) (v i*x) c := by
  have hh : ∀ p∈E,Word (letters v E) (v i*p) 1 :=
    fun p hp => Word.atom (mem_image.mpr ⟨(i,p),mem_product.mpr ⟨mem_univ _,hp⟩,rfl⟩)
  simpa only [mul_one] using subst_words hx hh

theorem shift_words (A : Data S q r) {g : Chart} (hg : g∈S)
    (hu : ∀ t∈levels q (A.m+(n+1)),Word E (1/t) c)
    (ha : a∈levels q (n+1)) :
    Word (letters A.w E) (g.2/a) (A.c*c) := by
  rw [div_eq_inv_mul]
  apply subst_words (A.words g hg)
  intro p hp
  obtain ⟨⟨i,t⟩,ht,rfl⟩ := mem_image.mp hp
  have h := scaled A.w i (hu _ (multiply (mem_product.mp ht).2 ha))
  change Word _ (a⁻¹*(A.w i/t)) _
  rw [show a⁻¹*(A.w i/t)=A.w i*(1/(t*a)) by simp only [div_eq_mul_inv,mul_inv];ring]
  exact h

theorem seed (A : Data S q r) (C : Cover q β) (n : ℕ) (hh : 1≤h) :
    ∃ B : Finset ℂ, 0∈B ∧
      Real.log B.card ≤ (r*β*size q (A.m+(n+1)+C.offset))*Real.log (↑(A.c*C.width*h):ℝ) ∧
      Inner S q n h B := by
  obtain ⟨E,he,hu⟩ := C.supply (A.m+(n+1))
  have hp := Nat.mul_pos (Nat.mul_pos A.pos C.pos) hh
  obtain ⟨B,h₀,hb,hm⟩ := Algebraic.additive (letters A.w E) hp
  refine ⟨B,h₀,?_,?_⟩
  · have hc : ((letters A.w E).card:ℝ) ≤ r*β*size q (A.m+(n+1)+C.offset) := by
      have h : (letters A.w E).card≤r*E.card := card_image_le.trans (by
        rw [card_product,card_univ,Fintype.card_fin])
      rw [mul_assoc]
      exact (Nat.cast_le.mpr h).trans (by rw [Nat.cast_mul];gcongr)
    have hz : 0<B.card := card_pos.mpr ⟨_,h₀⟩
    apply (Real.log_le_log (by positivity) (Nat.cast_le.mpr hb)).trans
    rw [Nat.cast_pow,Real.log_pow]
    exact mul_le_mul_of_nonneg_right hc (Real.log_natCast_nonneg _)
  intro g hg a ha
  apply (Nat.mul_le_mul_left _ ((shift_words A hg hu ha).shift hm).2).trans
  rw [←mul_assoc,mul_comm h]
  exact Nat.mul_div_le ..

end Shape

end ComplexGap

end Directions.Critical
