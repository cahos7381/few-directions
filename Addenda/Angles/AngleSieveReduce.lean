module

public import Addenda.Angles.AngleSieveUnpack

/-!
# Every large labelled model is a sum of an interior model and a small weak one
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleSieve

open scoped Classical
open AngleGrid AngleRay
variable {ι : Type} {a i j k l : ι} {t : ℤ} {M N J K d u m n b : ℕ}
  {f g : ι → ℝ} {z v w : ι → ℤ}

theorem grid_up {e : ι ≃ Fin (n+1)} (he : e a=0) (hg : onGrid a f N z) :
    onGrid 0 (f ∘ e.symm) N (z ∘ e.symm) := by
  refine ⟨hg.1,by rw [←he,Function.comp_apply,Equiv.symm_apply_apply,hg.2.1],?_⟩
  intro i j k l t ht
  exact hg.2.2 _ _ _ _ _ ht

theorem grid_down {e : ι ≃ Fin (n+1)} (he : e a=0) {x : Fin (n+1) → ℤ}
    (hg : onGrid 0 (f ∘ e.symm) N x) : onGrid a f N (x ∘ e) := by
  refine ⟨hg.1,by rw [Function.comp_apply,he,hg.2.1],?_⟩
  intro i j k l t ht
  simpa only [Function.comp_apply,Equiv.symm_apply_apply,fractions] using
    hg.2.2 (e i) (e j) (e k) (e l) t ht

theorem subtract [Fintype ι] (hg : onGrid a f N z)
    (hl : ceilingSize (Fintype.card ι)<N) :
    splitAt a f N z (tinyCost (Fintype.card ι)) := by
  obtain ⟨r,hr,e,he⟩ := number a
  obtain ⟨M,K,hN,hK,v,w,hz,hv,hw⟩ :=
    split_index (grid_up he hg) (by simpa [ceilingSize,hr] using hl)
  refine ⟨M,K,hN,by simpa [tinyCost,hr] using hK,v ∘ e,w ∘ e,?_,grid_down he hv,weak_down he hw⟩
  ext i
  simpa only [Function.comp_apply,Equiv.symm_apply_apply,Pi.add_apply] using congrFun hz (e i)

def support (a : ι) (f : ι → ℝ) : Set ℕ := {N | ∃ z, onGrid a f N z}
def boundary (a : ι) (f : ι → ℝ) : Set ℕ := {N | ∃ z, weakGrid a f N z}

theorem support_add (hm : M∈support a f) (hn : N∈boundary a f) : M+N∈support a f := by
  obtain ⟨z,hz⟩ := hm
  obtain ⟨v,hv⟩ := hn
  exact ⟨_,hz.combine hv⟩

theorem support_iff [Fintype ι] (hl : ceilingSize (Fintype.card ι)<N) :
    N∈support a f ↔ ∃ M K : ℕ,N=M+K ∧ M∈support a f ∧
      K∈boundary a f ∧ K≤tinyCost (Fintype.card ι) := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨M,K,he,hk,v,w,_,hv,hw⟩ := subtract h hl
    exact ⟨M,K,he,⟨_,hv⟩,⟨_,hw⟩,hk⟩
  rintro ⟨M,K,rfl,hm,hn,_⟩
  exact support_add hm hn

end AngleSieve

end Directions
