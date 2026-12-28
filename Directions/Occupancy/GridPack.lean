module

public import Directions.Occupancy.GridSplit
public import Directions.Occupancy.GridTwice

/-!
# Rectangular packing with a fixed number of graphs through a pair
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Strips

open Grid

variable {α ι : Type*} {T : Finset α} {x z : α → ℝ} {U V : Finset ℝ}
  {L K r s M : ℕ} {S : Finset Pt} {I : Finset ι} {R : ι → Pt → Prop}

def project (t : ℝ) (u : Quad ℂ) : Quad ℝ :=
  ⟨u.a.re+t*u.a.im,u.b.re+t*u.b.im,u.c.re+t*u.c.im⟩

theorem eval_project (t : ℝ) (u : Quad ℂ) (x : ℝ) :
    (project t u).eval x = (u.eval x).re + t*(u.eval x).im := by
  rw [Quad.real_eval,Quad.imag_eval]
  simp only [project,Quad.eval,Quad.realPart,Quad.imagPart]
  ring

theorem circle {f : Ratio ℂ} (h : ∀ i ∈ T, Ratio.chartRel wrap f (x i,z i)) :
    Curve T x z := by
  let D (i) := f.den.eval (x i)
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset (T.image fun i => -(D i).re / (D i).im)
  refine ⟨project t f.num,project t f.den,fun i hi => ?_⟩
  obtain ⟨hn,he⟩ := Ratio.converted (h i hi)
  change D i ≠ 0 at hn
  change (z i:ℂ)*D i = f.num.eval (x i) at he
  refine ⟨?_,?_⟩
  · rw [eval_project]
    change (D i).re + t*(D i).im ≠ 0
    intro ha
    by_cases hz : (D i).im = 0
    · exact hn (Complex.ext (by simpa [hz] using ha) hz)
    exact ht (mem_image.mpr ⟨i,hi,(div_eq_iff hz).mpr (by linarith)⟩)
  · dsimp
    rw [eval_project,eval_project,←he]
    simp [D,mul_re,mul_im]
    ring

theorem hyper {f : Ratio ℝ} (h : ∀ i ∈ S, f.realRel i) :
    Curve S Prod.fst Prod.snd := by
  refine ⟨⟨1,-f.a,0⟩,⟨0,-f.c,f.b⟩,fun i hi => ?_⟩
  have hd := (h i hi).den
  have he := (h i hi).eq
  refine ⟨?_,?_⟩
  · simpa [Quad.eval,sub_eq_add_neg,add_comm] using hd
  unfold Quad.eval
  dsimp
  linear_combination he

theorem para {f : Parabolic} (h : ∀ i ∈ S, f.At i) : Curve S Prod.fst Prod.snd := by
  refine ⟨⟨1,f.a,f.b⟩,⟨0,1,-f.c⟩,fun i hi => ?_⟩
  exact ⟨by simpa [Quad.eval,sub_eq_add_neg] using (h i hi).den,
    by simpa [Quad.eval,sub_eq_add_neg] using (h i hi).eq⟩

def key (U V : Finset ℝ) (L K : ℕ) (p : Pt) :=
  (Grid.rank U p.1 % L,Grid.rank V p.2 % K)

theorem pack {W : ι → Finset Pt} (hl : 0 < L) (hk : 0 < K)
    (hs : ∀ i ∈ I, W i ⊆ U ×ˢ V)
    (hb : ∀ i ∈ I, ((W i).image (box U V L K)).card + s ≤ (W i).card)
    (hr : ∀ i ∈ I, ∀ p ∈ W i, R i p)
    (hd : ∀ p q : Pt, p ≠ q → ∀ J ⊆ I, (∀ i ∈ J, R i p ∧ R i q) → J.card ≤ M) :
    I.card*s*2 ≤ U.card*V.card*(L*K)*M := by
  classical
  have hc : ∀ p ∈ U ×ˢ V, key U V L K p ∈ range L ×ˢ range K :=
    fun _ _ => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hl),mem_range.mpr (Nat.mod_lt _ hk)⟩
  have hi : ∀ p ∈ U ×ˢ V, ∀ q ∈ U ×ˢ V, box U V L K p = box U V L K q →
      key U V L K p = key U V L K q → p = q := by
    intro p hp q hq he hf
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    obtain ⟨h₃,h₄⟩ := mem_product.mp hq
    exact Prod.ext (rank_recover h₁ h₃ (congrArg Prod.fst he) (congrArg Prod.fst hf))
      (rank_recover h₂ h₄ (congrArg Prod.snd he) (congrArg Prod.snd hf))
  have hp (p q : Pt) (hn : p ≠ q) : (I.filter fun i => p ∈ W i ∧ q ∈ W i).card ≤ M := by
    apply hd p q hn _ (filter_subset ..)
    intro i hi
    obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hi
    exact ⟨hr _ h₁ _ h₂,hr _ h₁ _ h₃⟩
  have h := Blocks.pack_twice hc hi hs hb hp
  rwa [card_product,card_product,card_range,card_range] at h

theorem graphs (hl : 0 < L) (hk : 0 < K)
    (hh : ∀ i ∈ I, Hits (R i) U V r)
    (hg : ∀ i ∈ I, ∀ S : Finset Pt, (∀ p ∈ S, R i p) → Curve S Prod.fst Prod.snd)
    (hs : U.card/L+3+(V.card/K+1)*2+s ≤ r)
    (hd : ∀ p q : Pt, p ≠ q → ∀ J ⊆ I, (∀ i ∈ J, R i p ∧ R i q) → J.card ≤ M) :
    I.card*s*2 ≤ U.card*V.card*(L*K)*M := by
  unfold Hits at hh
  choose! W hW hn hr using hh
  exact pack hl hk hW (fun i hi => (Nat.add_le_add_right
    (thin (hW i hi) hl hk (hg i hi _ (hr i hi))) _).trans (hs.trans (hn i hi))) hr hd

end Strips

end Directions
