/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Mahler.AQNoise

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

open Polynomial IntermediateField
open scoped ComplexConjugate
variable {q x y : ℂ} {H n i : ℕ}

namespace Height

open MeasureGrowth.Alphabet Complex
variable {L : Type*} [Field L] {α x' y' : L} {K k m a : ℕ}

def either (α : L) (p q : L×L) : Prop := Apart α p.1 q.1 ∨ Apart α p.2 q.2

theorem either.ne {p q : L×L} (h : either α p q) : p≠q := by
  intro he
  subst q
  exact h.elim (fun he => he.ne rfl) (fun he => he.ne rfl)

theorem either.shift {p q : L×L} (h : either α p q) (u : L×L) :
    either α (u+p) (u+q) :=
  h.imp (fun he => he.shift _) (fun he => he.shift _)

def sepFamily (α : L) (S : Finset (L×L)) : Prop :=
  ∀ p∈S, ∀ r∈S, p≠r → either α p r

def pairBox (K : ℕ) (α : L) (m : ℕ) := box K α m ×ˢ box K α m

def combine (α : L) (k : ℕ) (p u : L×L) :=
  (u.1+α^k*p.1,u.2+α^k*p.2)

theorem combine_mem {p u : L×L} (hp : p∈pairBox K α n) (hu : u∈pairBox K α k) :
    combine α k p u ∈ pairBox K α (k+n) := by
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  obtain ⟨h₁,h₂⟩ := mem_product.mp hu
  exact mem_product.mpr ⟨box_join h₁ hx,box_join h₂ hy⟩

theorem either.combine_high {p r u v : L×L} (hh : either α p r)
    (hu : u∈pairBox K α k) (hv : v∈pairBox K α k) :
    either α (combine α k p u) (combine α k r v) := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hu
  obtain ⟨h₃,h₄⟩ := mem_product.mp hv
  exact hh.imp (fun he => he.high h₁ h₃) (fun he => he.high h₂ h₄)

theorem either.combine_low {u v : L×L} (hh : either α u v) (p : L×L) (k : ℕ) :
    either α (combine α k p u) (combine α k p v) := by
  have he (u : L×L) : combine α k p u=(α^k*p.1,α^k*p.2)+u :=
    Prod.ext (add_comm ..) (add_comm ..)
  rw [he,he]
  exact hh.shift _

theorem sepFamily.image {U : Type*} {S : Finset U} (f : U → L×L)
    (hf : ∀ p∈S, ∀ q∈S, p≠q → either α (f p) (f q)) :
    (S.image f).card=S.card ∧ sepFamily α (S.image f) := by
  constructor
  · exact card_image_iff.mpr (fun p hp q hq he => by_contra fun h => (hf p hp q hq h).ne he)
  intro x hx y hy he
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  exact hf p hp q hq (fun h => he (congrArg f h))

theorem sepFamily.join {S : Finset (L×L)} {T : S → Finset (L×L)}
    (hS : S ⊆ pairBox K α n) (hs : sepFamily α S) (hc : S.card=(a^n)^2)
    (hT : ∀ p, T p ⊆ pairBox K α k) (ht : ∀ p, sepFamily α (T p))
    (hd : ∀ p, (T p).card=(a^k)^2) :
    ∃ U ⊆ pairBox K α (k+n), U.card=(a^(k+n))^2 ∧ sepFamily α U ∧
      ∀ x∈U, ∃ p : S, ∃ u∈T p, x=combine α k p u := by
  let W := S.attach.sigma (α:=fun _ => L×L) T
  let f := fun z : (p : S) × (fun _ => L×L) p => combine α k z.1 z.2
  have hh : ∀ p∈W, ∀ q∈W, p≠q → either α (f p) (f q) := by
    rintro ⟨p,u⟩ hp ⟨q,v⟩ hq he
    have hu : u∈T p := (mem_sigma.mp hp).2
    have hv : v∈T q := (mem_sigma.mp hq).2
    by_cases h : p=q
    · subst q
      exact (ht p _ hu _ hv (fun h => he (by rw [h]))).combine_low p k
    exact (hs p p.property q q.property (fun h' => h (Subtype.ext h'))).combine_high
      (hT p hu) (hT q hv)
  obtain ⟨h₁,h₂⟩ := sepFamily.image f hh
  refine ⟨W.image f,?_,?_,h₂,?_⟩
  · intro z hz
    obtain ⟨⟨p,u⟩,hu,rfl⟩ := mem_image.mp hz
    exact combine_mem (hS p.property) (hT p (mem_sigma.mp hu).2)
  · rw [h₁,card_sigma]
    simp only [hd,sum_const,card_attach,hc,smul_eq_mul,pow_add,mul_pow]
    ring
  intro z hz
  obtain ⟨⟨p,u⟩,hu,rfl⟩ := mem_image.mp hz
  exact ⟨p,u,(mem_sigma.mp hu).2,rfl⟩

end Height

end ComplexGap


end Directions.Critical
