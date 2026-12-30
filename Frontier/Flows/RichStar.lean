/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichBridge

/-!
# Extracting a dense lifted configuration from a separated star
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

open _root_.Directions.BandGap.Lift.Incidence Filter Function
open Directions.LatticeGap

variable {P : Finset ℂ} {Q F : ℤ → ℂ} {g : ℤ → ℤ → ℤ}
  {S X U Y Z E : Finset ℤ} {K n L m N H C B J A : ℕ} {x a b d e i j : ℤ}
  {v u z τ c : ℤ → ℝ} {δ : ℝ}

theorem survivor {a b d e : ℤ}
    (h : (a,b,d,e) ∈ survivors g S Q K B E X U Y Z) :
    a ∈ X ∧ b ∈ U ∧ d ∈ Y ∧ e ∈ Z ∧
      b ∉ block g S Q K E a ∧
      d ∉ block g S Q K (E ∪ band B (g a b)) a ∧
      e ∉ block g S Q K (E ∪ band B (g a b) ∪ band B (g a d)) a ∧
      d ∉ block g S Q K E b ∧ e ∉ block g S Q K E b ∧ e ∉ block g S Q K E d := by
  simp only [survivors,chain_mem] at h
  obtain ⟨ha,hb,hd,he⟩ := h
  obtain ⟨hb,hab⟩ := mem_sdiff.mp hb
  obtain ⟨hd,h₁⟩ := mem_sdiff.mp hd
  obtain ⟨he,h₂⟩ := mem_sdiff.mp he
  simp only [mem_union,not_or] at h₁ h₂
  exact ⟨ha,hb,hd,he,hab,h₁.1,h₂.1.1,h₁.2,h₂.1.2,h₂.2⟩

namespace Bridge

variable (h : Bridge g v u τ z c δ n N B C H Q F)
include h

theorem pack_inj {A : Finset Four} (hA : ∀ w ∈ A, inside n w) :
    Set.InjOn (package Q) A := by
  rintro ⟨a,b,d,e⟩ hw ⟨x,y,w,t⟩ hv he
  obtain ⟨ha,hb,hd,hE⟩ := hA _ hw
  obtain ⟨hx,hy,hw',ht⟩ := hA _ hv
  simp only [package,Prod.mk.injEq] at he
  exact Prod.ext (h.inj ha hx he.1) (Prod.ext (h.inj hb hy he.2.1)
    (Prod.ext (h.inj hd hw' he.2.2.1) (h.inj hE ht he.2.2.2)))

theorem extract (hs : Stars v z δ n (2*m)) (hr : (rare (Tail.axis n) Q K m).card < m)
    (he : K*(unusual τ c 0 B N).card ≤ m) (hb : K*(2*B+1) ≤ m) :
    ∃ A : Finset Quad, m^4 ≤ A.card ∧
      (∀ w ∈ A, Configuration (Incidence.coords v u z n Q) ((Tail.axis n).image Q)
        (Incidence.dictionary τ c B C N) (menu τ c B C N F) H w) ∧
      ∀ w ∈ A, light ((Tail.axis n).image Q) K w := by
  obtain ⟨X,U,Y,Z,hx,hu,hy,hz,hf⟩ := hs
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
  obtain ⟨ha,hb,hd,he⟩ := hI _ hw
  obtain ⟨lab,hab⟩ := clean_edge h.inj ha hb (apart h.positive hF.ab) hab
  obtain ⟨lad,had⟩ := clean_edge h.inj ha hd (apart h.positive hF.ac) had
  obtain ⟨lae,hae⟩ := clean_edge h.inj ha he (apart h.positive hF.ad) hae
  exact ⟨h.count ha hb hd he hF hab had hae
    (clean_edge h.inj hb hd (apart h.positive hF.bc) hbd).2
    (clean_edge h.inj hb he (apart h.positive hF.bd) hbe).2
    (clean_edge h.inj hd he (apart h.positive hF.cd) hde).2,lab,lad,lae⟩

end Bridge

end Directions.BandGap.Lift.Rich
