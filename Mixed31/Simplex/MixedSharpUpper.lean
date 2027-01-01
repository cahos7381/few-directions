/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Simplex.MixedSharpUniform

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Sharp upper bound for one translation, base b, and d arbitrary nonzero multipliers. -/

namespace ComplexGap

namespace MixedSharp

open Wulff
open scoped Topology

variable {d r n b k h c m : ℕ} {q : Fin (d+1) → ℂˣ} {S : Finset Chart}
  {A B W : Finset ℂ} {x : ℂ}

open Real Two

def family (b : ℕ) (v : Fin d → ℂ) : Finset Chart :=
  insert (1,1) (insert ((b:ℂ),0) (univ.image fun i => (v i,0)))

def boundary (b : ℕ) (v : Fin d → ℂ) (A : Finset ℂ) :=
  ((A.image (·+1) ∪ A.image ((b:ℂ)*·) ∪ (univ.biUnion fun i => A.image (v i*·))) \ A).card

theorem family_card (b : ℕ) (v : Fin d → ℂ) : (family b v).card≤d+2 := by
  unfold family
  apply (card_insert_le ..).trans
  apply Nat.add_le_add_right
  apply (card_insert_le ..).trans
  apply Nat.add_le_add_right
  exact card_image_le.trans (by simp)

theorem boundary_eq (b : ℕ) (v : Fin d → ℂ) (A : Finset ℂ) :
    boundary b v A=(joint (family b v) A).card := by
  unfold boundary joint outputs family
  rw [biUnion_insert,biUnion_insert,union_assoc]
  have he : (univ.image (fun i => (v i,(0:ℂ)))).biUnion (fun z => A.image (act z)) =
      univ.biUnion (fun i => A.image (v i*·)) := by
    ext x
    simp [act]
  rw [he,show act (1,1)=(·+(1:ℂ)) by funext x;simp [act],
    show act ((b:ℂ),0)=((b:ℂ)*·) by funext x;simp [act]]

theorem translated {r : ℕ} (w : Fin r → ℂ) (q : Fin (d+1) → ℂˣ) (S : Finset Chart)
    (h : ∀ g∈S,g.2=0 ∨ ∃ i,g.2=w i) :
    ∃ D : Data S q r,D.c≤1 ∧ D.m≤0 := by
  refine ⟨⟨w,0,1,one_pos,?_⟩,le_rfl,le_rfl⟩
  intro g hg
  rcases h g hg with hz | ⟨i,he⟩
  · rw [hz]
    exact Algebraic.Word.zero.weaken (Nat.zero_le _)
  rw [he]
  exact Algebraic.Word.atom (mem_image.mpr
    ⟨(i,1),mem_product.mpr ⟨mem_univ _,Wulff.one q 0⟩,div_one _⟩)

theorem simple {v : Fin d → ℂ} (hb : 1≤b) (hv : ∀ i,v i≠0) :
    ∃ q : Fin (d+1) → ℂˣ,(q 0:ℂ)=b ∧ Allowed (family b v) q ∧
      ∃ D : Data (family b v) q 1,D.c≤1 ∧ D.m≤0 := by
  let q : Fin (d+1) → ℂˣ :=
    Fin.cons (Units.mk0 (b:ℂ) (Nat.cast_ne_zero.mpr (by omega))) (fun i => Units.mk0 (v i) (hv i))
  refine ⟨q,by simp [q],?_,?_⟩
  · intro g hg
    rcases mem_insert.mp hg with rfl|hg
    · exact Or.inl rfl
    rcases mem_insert.mp hg with rfl|hg
    · exact Or.inr ⟨0,by simp [q]⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hg
    exact Or.inr ⟨i.succ,by simp [q]⟩
  apply translated (fun _ => 1)
  intro g hg
  rcases mem_insert.mp hg with rfl|hg
  · exact Or.inr ⟨0,rfl⟩
  rcases mem_insert.mp hg with rfl|hg
  · exact Or.inl rfl
  obtain ⟨i,_,rfl⟩ := mem_image.mp hg
  exact Or.inl rfl

def constant (d b : ℕ) : ℝ := log b*((d:ℝ)+1)^(d+1)/(d+1).factorial

theorem one_rate (d b : ℕ) : rate d 1 b=constant d b := by
  unfold rate coefficient constant
  push_cast
  ring

theorem upper (d : ℕ) (hb : 2≤b) {a : ℝ} (ha : constant d b<a) (w : ℕ) :
    ∀ᶠ k : ℕ in atTop,∀ q : Fin d → ℂ,(∀ i,q i≠0) →
      ∀ W : Finset ℂ,W.card≤w → ∃ A : Finset ℂ,W⊆A ∧ A.card=k ∧
        ((boundary b q A:ℝ)/k)^(d+1)*log k<a := by
  have hb' : 1≤b := by omega
  rw [←one_rate] at ha
  filter_upwards [uniform d 1 b 1 0 (d+2) w hb' le_rfl ha] with k hk
  intro q hq W hW
  obtain ⟨u,hu,hs,D,hc,hm⟩ := simple hb' hq
  obtain ⟨A,hA,hk',hj⟩ := hk u hu (family b q) (family_card b q) hs D hc hm W hW
  exact ⟨A,hA,hk',by rwa [boundary_eq]⟩

theorem doubling {a : ℝ} (ha : 2*log 2<a) (w : ℕ) :
    ∀ᶠ k : ℕ in atTop,∀ q : ℂ,q≠0 → ∀ W : Finset ℂ,W.card≤w →
      ∃ A : Finset ℂ,W⊆A ∧ A.card=k ∧
        ((((A.image (·+1) ∪ A.image ((2:ℂ)*·) ∪ A.image (q*·)) \ A).card:ℝ)/k)^2*log k<a := by
  have h : constant 1 2=2*log 2 := by norm_num [constant,Nat.factorial];ring
  filter_upwards [upper 1 le_rfl (h.trans_lt ha) w] with k hk
  intro q hq W hW
  simpa [boundary] using hk (fun _ => q) (fun _ => hq) W hW

end MixedSharp

end ComplexGap

end Directions.Critical
