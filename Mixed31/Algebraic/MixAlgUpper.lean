/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Algebraic.MixAlgUniform

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Universal simplex upper constants for algebraic dilation and simultaneous translations. -/

namespace ComplexGap

namespace MixedMahler

open Wulff Real Polynomial
open scoped Topology Pointwise

variable {d r n k h c m : ℕ} {q : Fin (d+1) → ℂˣ} {S : Finset Chart}
  {A B W : Finset ℂ} {x u : ℂ} {P : ℤ[X]}

open Two

def family (u : ℂ) (q : Fin d → ℂ) (v : Fin r → ℂ) : Finset Chart :=
  insert (u,0) ((univ.image fun i => (q i,(0:ℂ))) ∪ (univ.image fun j => ((1:ℂ),v j)))

def boundary (u : ℂ) (q : Fin d → ℂ) (v : Fin r → ℂ) (A : Finset ℂ) :=
  ((A.image (u*·) ∪ (univ.biUnion fun i => A.image (q i*·)) ∪
     (univ.biUnion fun j => A.image (·+v j))) \ A).card

theorem family_card (u : ℂ) (q : Fin d → ℂ) (v : Fin r → ℂ) :
    (family u q v).card≤d+r+1 := by
  unfold family
  apply (card_insert_le ..).trans
  apply Nat.add_le_add_right
  exact (card_union_le ..).trans ((Nat.add_le_add card_image_le card_image_le).trans_eq (by simp))

theorem boundary_eq (u : ℂ) (q : Fin d → ℂ) (v : Fin r → ℂ) (A : Finset ℂ) :
    boundary u q v A=(joint (family u q v) A).card := by
  unfold boundary joint outputs family
  rw [biUnion_insert,union_biUnion,union_assoc]
  have he : (univ.image (fun i => (q i,(0:ℂ)))).biUnion (fun z => A.image (act z)) =
      univ.biUnion (fun i => A.image (q i*·)) := by
    ext x
    simp [act]
  have hf : (univ.image (fun j => ((1:ℂ),v j))).biUnion (fun z => A.image (act z)) =
      univ.biUnion (fun j => A.image (·+v j)) := by
    ext x
    simp only [mem_biUnion,mem_image,mem_univ,exists_exists_and_eq_and,act,one_mul]
  rw [he,hf,show act (u,0)=(u*·) by funext x;simp [act]]

theorem present {Q : Fin d → ℂ} (hu : u≠0) (hQ : ∀ i,Q i≠0) (v : Fin r → ℂ) :
    ∃ q : Fin (d+1) → ℂˣ,(q 0:ℂ)=u ∧ Allowed (family u Q v) q ∧
      ∃ D : Data (family u Q v) q r,D.c≤1 ∧ D.m≤0 := by
  let q : Fin (d+1) → ℂˣ :=
    Fin.cons (Units.mk0 u hu) (fun i => Units.mk0 (Q i) (hQ i))
  refine ⟨q,by simp [q],?_,?_⟩
  · intro g hg
    rcases mem_insert.mp hg with rfl|hg
    · exact Or.inr ⟨0,by simp [q]⟩
    rcases mem_union.mp hg with hg|hg
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hg
      exact Or.inr ⟨i.succ,by simp [q]⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hg
    exact Or.inl rfl
  apply MixedSharp.translated v
  intro g hg
  rcases mem_insert.mp hg with rfl|hg
  · exact Or.inl rfl
  rcases mem_union.mp hg with hg|hg
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hg
    exact Or.inl rfl
  obtain ⟨i,_,rfl⟩ := mem_image.mp hg
  exact Or.inr ⟨i,rfl⟩

/-- The threshold is uniform in all coordinates, in the algebraic root and in the marks. -/
theorem upper (d r : ℕ) (hp : P≠0) {a : ℝ} (ha : rate d r P<a) (w : ℕ) :
    ∀ᶠ k : ℕ in atTop,∀ u : ℂ,u≠0 → aeval u P=0 →
      ∀ q : Fin d → ℂ,(∀ i,q i≠0) → ∀ v : Fin r → ℂ,
      ∀ W : Finset ℂ,W.card≤w → ∃ A : Finset ℂ,W⊆A ∧ A.card=k ∧
        ((boundary u q v A:ℝ)/k)^(d+1)*log k<a := by
  filter_upwards [uniform d r 1 0 (d+r+1) w hp le_rfl ha] with k hk
  intro u hu hz q hq v W hW
  obtain ⟨Q,hQ,hs,D,hc,hm⟩ := present hu hq v
  obtain ⟨A,hA,hk',hj⟩ := hk Q (by rw [hQ];exact hz) (family u q v)
    (family_card u q v) hs D hc hm W hW
  exact ⟨A,hA,hk',by rwa [boundary_eq]⟩

theorem alone (r : ℕ) (hp : P≠0) {a : ℝ} (ha : r*log (Two.M P)<a) (w : ℕ) :
    ∀ᶠ k : ℕ in atTop,∀ u : ℂ,u≠0 → aeval u P=0 →
      ∀ v : Fin r → ℂ,∀ W : Finset ℂ,W.card≤w →
      ∃ A : Finset ℂ,W⊆A ∧ A.card=k ∧
        (((((A.image (u*·) ∪ univ.biUnion (fun j => A.image (·+v j))) \ A).card:ℝ)/k)*
          log k)<a := by
  have hu : rate 0 r P=r*log (Two.M P) := by simp [rate]
  filter_upwards [upper 0 r hp (hu.trans_lt ha) w] with k hk
  intro u h₀ hz v W hW
  simpa [boundary] using hk u h₀ hz (fun _ => 1) (fun _ => one_ne_zero) v W hW

end MixedMahler

end ComplexGap

end Directions.Critical
