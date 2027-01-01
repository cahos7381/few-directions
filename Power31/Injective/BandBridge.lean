/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.BandRow

/-!
# The restricted dictionary and packet of witnesses

Derived from the corresponding simultaneous-crossing lemma of Few Directions 0.4.0.
The change is that a common bound on the heights is needed only at the four
clusters of witnesses. Marks at other particles are unrestricted.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich.Bands

open _root_.Directions.BandGap.Lift.Incidence Filter Function
open Directions.LatticeGap

variable {P : Finset ℂ} {Q F : ℤ → ℂ} {g : ℤ → ℤ → ℤ}
  {S X U Y Z E : Finset ℤ} {K n L m N H C B J A : ℕ} {x a b d e i j : ℤ}
  {v u z τ c : ℤ → ℝ} {δ : ℝ} {Γ : Set ℤ}

structure BandBridge (Γ : Set ℤ) (g : ℤ → ℤ → ℤ) (v u τ z c : ℤ → ℝ) (δ : ℝ)
    (n N B C H : ℕ) (Q F : ℤ → ℂ) : Prop where
  row : BandRow Γ g v u τ z c
  positive : 0 < δ
  scope : BandScope Γ g v z c δ n N C
  inj : Set.InjOn Q (Tail.axis n)
  read : Reads (Tail.axis n) Q F g
  short : Short (Incidence.dictionary τ c B C N) H

namespace BandBridge

variable (h : BandBridge Γ g v u τ z c δ n N B C H Q F)
include h

theorem edge (ti : i ∈ Γ) (tj : j ∈ Γ) (hi : i ∈ Tail.axis n) (hj : j ∈ Tail.axis n)
    (hgap : Incidence.gap δ (marks v z i) (marks v z j))
    (hok : g i j ∉ unusual τ c 0 B N) :
    g i j ∈ legal τ c B C N ∧
    Edge (Incidence.coords v u z n Q) (Incidence.dictionary τ c B C N) (menu τ c B C N F)
      (Q i) (Q j) (tag τ c (g i j)) := by
  obtain ⟨ht,hc⟩ := h.scope hi hj ti tj hgap
  have he := apart h.positive hgap
  have hl : g i j ∈ legal τ c B C N :=
    mem_filter.mpr ⟨ht,fun hr => hok (mem_filter.mpr ⟨ht,hr⟩),hc⟩
  refine ⟨hl,h.row.chord h.inj hi hj ti tj he,mem_image_of_mem _ hl,?_⟩
  rw [h.read hi hj he]
  exact menu_mem hl

theorem different (hi : i ∈ Tail.axis n) (hj : j ∈ Tail.axis n)
    (hgap : Incidence.gap δ (marks v z i) (marks v z j)) : Q i ≠ Q j :=
  fun hh => apart h.positive hgap (h.inj hi hj hh)

theorem clean (ta : a ∈ Γ) (ti : i ∈ Γ) (tj : j ∈ Γ) (hi : g a i ∈ legal τ c B C N)
    (h₁ : Incidence.gap δ (marks v z a) (marks v z i))
    (h₂ : Incidence.gap δ (marks v z a) (marks v z j))
    (he : Incidence.ray (marks v z a) (marks v z i) ≠ Incidence.ray (marks v z a) (marks v z j))
    (hb : g a j ∉ band B (g a i)) :
    Clean (Incidence.dictionary τ c B C N) H (tag τ c (g a i)) (tag τ c (g a j)) := by
  have hx := apart h.positive h₁
  have hy := apart h.positive h₂
  rw [h.row.ray_eq ta ti hx,h.row.ray_eq ta tj hy] at he
  exact h.short.clean (fun hh => hb (time_near hi hh)) he

theorem count (ta : a ∈ Γ) (tb : b ∈ Γ) (td : d ∈ Γ) (te : e ∈ Γ)
    (ha : a ∈ Tail.axis n) (hb : b ∈ Tail.axis n) (hd : d ∈ Tail.axis n)
    (he : e ∈ Tail.axis n)
    (hf : Fan δ (marks v z a) (marks v z b) (marks v z d) (marks v z e))
    (hab : g a b ∉ unusual τ c 0 B N)
    (had : g a d ∉ unusual τ c 0 B N ∪ band B (g a b))
    (hae : g a e ∉ unusual τ c 0 B N ∪ band B (g a b) ∪ band B (g a d))
    (hbd : g b d ∉ unusual τ c 0 B N)
    (hbe : g b e ∉ unusual τ c 0 B N)
    (hde : g d e ∉ unusual τ c 0 B N) :
    Configuration (Incidence.coords v u z n Q) ((Tail.axis n).image Q)
      (Incidence.dictionary τ c B C N) (menu τ c B C N F) H (package Q (a,b,d,e)) := by
  simp only [mem_union,not_or] at had hae
  obtain ⟨h₁,h₁'⟩ := h.edge ta tb ha hb hf.ab hab
  obtain ⟨h₂,h₂'⟩ := h.edge ta td ha hd hf.ac had.1
  obtain ⟨_,h₃'⟩ := h.edge ta te ha he hf.ad hae.1.1
  have h₄ := (h.edge tb td hb hd hf.bc hbd).2
  have h₅ := (h.edge tb te hb he hf.bd hbe).2
  have h₆ := (h.edge td te hd he hf.cd hde).2
  refine ⟨⟨mem_image_of_mem _ ha,mem_image_of_mem _ hb,mem_image_of_mem _ hd,mem_image_of_mem _ he,
    h.different ha hb hf.ab,h.different ha hd hf.ac,h.different ha he hf.ad,
    h.different hb hd hf.bc,h.different hb he hf.bd,h.different hd he hf.cd⟩,
    _,_,_,_,_,_,h₁',h₃',h₂',h₅,h₆,h₄,h.clean ta tb te h₁ hf.ab hf.ad hf.right hae.1.2,?_,
    h.clean ta tb td h₁ hf.ab hf.ac hf.left had.2⟩
  have hm := hf.ends
  rw [h.row.ray_eq ta td (apart h.positive hf.ac),h.row.ray_eq ta te (apart h.positive hf.ad)] at hm
  exact h.short.clean (fun hh => hae.2 (time_near h₂ hh.symm)) hm.symm

theorem pack_inj {A : Finset Four} (hA : ∀ w ∈ A, inside n w) :
    Set.InjOn (package Q) A := by
  rintro ⟨a,b,d,e⟩ hw ⟨x,y,w,t⟩ hv he
  obtain ⟨ha,hb,hd,hE⟩ := hA _ hw
  obtain ⟨hx,hy,hw',ht⟩ := hA _ hv
  simp only [package,Prod.mk.injEq] at he
  exact Prod.ext (h.inj ha hx he.1) (Prod.ext (h.inj hb hy he.2.1)
    (Prod.ext (h.inj hd hw' he.2.2.1) (h.inj hE ht he.2.2.2)))

theorem extract (hs : MarkedStars Γ v z δ n (2*m)) (hr : (rare (Tail.axis n) Q K m).card < m)
    (he : K*(unusual τ c 0 B N).card ≤ m) (hb : K*(2*B+1) ≤ m) :
    ∃ A : Finset Quad, m^4 ≤ A.card ∧
      (∀ w ∈ A, Configuration (Incidence.coords v u z n Q) ((Tail.axis n).image Q)
        (Incidence.dictionary τ c B C N) (menu τ c B C N F) H w) ∧
      ∀ w ∈ A, light ((Tail.axis n).image Q) K w := by
  obtain ⟨X,U,Y,Z,hx,hu,hy,hz,tx,tu,ty,tz,hf⟩ := hs
  let T := rare (Tail.axis n) Q K m
  let D := survivors g (Tail.axis n) Q K B (unusual τ c 0 B N)
    (X \ T) (U \ T) (Y \ T) (Z \ T)
  have hd : m^4 ≤ D.card := survive_many h.inj h.read he hb (ample_of_cluster hx hr)
    (ample_of_cluster hu hr) (ample_of_cluster hy hr) (ample_of_cluster hz hr)
  have hI : ∀ w ∈ D, inside n w := by
    rintro ⟨a,b,d,e⟩ hw
    obtain ⟨ha,hb,hd,he,_⟩ := survivor hw
    exact ⟨hx.inside (mem_sdiff.mp ha).1,hu.inside (mem_sdiff.mp hb).1,
      hy.inside (mem_sdiff.mp hd).1,hz.inside (mem_sdiff.mp he).1⟩
  refine ⟨D.image (package Q),by rw [card_image_of_injOn (h.pack_inj hI)];exact hd,?_⟩
  rw [← forall₂_and]
  intro w hw'
  obtain ⟨⟨a,b,d,e⟩,hw,rfl⟩ := mem_image.mp hw'
  obtain ⟨ha,hb,hd,he,hab,had,hae,hbd,hbe,hde⟩ := survivor hw
  have hF := hf a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1 d
    (mem_sdiff.mp hd).1 e (mem_sdiff.mp he).1
  have ta := tx _ (mem_sdiff.mp ha).1
  have tb := tu _ (mem_sdiff.mp hb).1
  have td := ty _ (mem_sdiff.mp hd).1
  have te := tz _ (mem_sdiff.mp he).1
  obtain ⟨ha,hb,hd,he⟩ := hI _ hw
  obtain ⟨lab,hab⟩ := clean_edge h.inj ha hb (apart h.positive hF.ab) hab
  obtain ⟨lad,had⟩ := clean_edge h.inj ha hd (apart h.positive hF.ac) had
  obtain ⟨lae,hae⟩ := clean_edge h.inj ha he (apart h.positive hF.ad) hae
  exact ⟨h.count ta tb td te ha hb hd he hF hab had hae
    (clean_edge h.inj hb hd (apart h.positive hF.bc) hbd).2
    (clean_edge h.inj hb he (apart h.positive hF.bd) hbe).2
    (clean_edge h.inj hd he (apart h.positive hF.cd) hde).2,lab,lad,lae⟩

end BandBridge

end Directions.BandGap.Lift.Rich.Bands
