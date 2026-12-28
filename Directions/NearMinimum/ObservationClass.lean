module

public import Directions.NearMinimum.ObservationSample

/-!
# Applying the normalized difference bound inside one class of triangles
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Observers

open Corners Grid Views Views.Spread Dilations
open scoped Classical

variable {P S O X Y : Finset ℂ} {a b d : Tri} {p q x y u v z w : ℂ}
    {I J : Finset ℕ} {V U : ℕ → Finset ℂ} {T : ℕ → Tri}
    {i j n m N r c K L H h g B M : ℕ} {k : Key} {F : PlaneMap}
    {e f : ℕ × ℂ}
namespace Sample
variable (cfg : Sample P I T V)
include cfg

theorem scale (hh : ∀ i ∈ I, sides (T i) = k) (he : I.Nonempty) :
    ∃ w : ℂ, ∃ s : ℂ → ℝ, (∀ i ∈ I, s (T i).a ≠ 0) ∧
      ∀ i ∈ I, (T i).b-(T i).a = s (T i).a • w := by
  obtain ⟨j,hj⟩ := he
  let w := (T j).b-(T j).a
  let f := fun i => (T i).a
  have hs (i) (hi : i ∈ I) := factor
    (sub_ne_zero.mpr (cfg.triangles i hi).2.2.2.1.symm)
    (sub_ne_zero.mpr (cfg.triangles j hj).2.2.2.1.symm)
    (congrArg Prod.fst ((hh i hi).trans (hh j hj).symm))
  choose! s hn ht using hs
  let g := Function.invFunOn f ↑I
  have hg (i) (hi : i ∈ I) : g (T i).a=i := (cfg.start hh).leftInvOn_invFunOn hi
  exact ⟨w,fun x => s (g x),fun i hi => by dsimp only;rw [hg _ hi];exact hn i hi,
    fun i hi => by dsimp only;rw [hg _ hi];exact ht i hi⟩

theorem single_class (hh : ∀ i ∈ I, sides (T i) = k) :
    (bill I T V)^5 ≤ 65536*I.card^6*P.card^6*additive P := by
  rcases I.eq_empty_or_nonempty with h|h
  · subst I
    simp [bill,energy,equal,entries]
  let S := I.image fun i => (T i).a
  obtain ⟨w,s,hs,ht⟩ := cfg.scale hh h
  have hv : Valid s S := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact hs i hi
  have hm : S ⊆ P := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact (cfg.triangles i hi).1
  rw [←show S.card=I.card from card_image_of_injOn (cfg.start hh)]
  apply le_trans _ (mixed_bound cfg.gen hm hv)
  apply Nat.pow_le_pow_left
  let f := fun e : ℕ × ℂ => ((T e.1).a,e.2)
  have hf : ∀ e ∈ entries I V, f e ∈ S ×ˢ P := by
    intro e he
    obtain ⟨hi,hp⟩ := entry.mp he
    exact mem_product.mpr ⟨mem_image_of_mem _ hi,cfg.sub _ hi hp⟩
  have hi : Set.InjOn f ↑(entries I V) := by
    intro e he e' he' h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact Prod.ext (cfg.start hh (entry.mp he).1 (entry.mp he').1 h₁) h₂
  apply card_le_card_of_injOn (fun z => (f z.1,f z.2))
  · rintro ⟨e,e'⟩ hu
    obtain ⟨he,he',heq⟩ := eq_mem.mp hu
    obtain ⟨hi,hp⟩ := entry.mp he
    obtain ⟨hj,hq⟩ := entry.mp he'
    exact eq_mem.mpr ⟨hf _ he,hf _ he',normalized cfg.gen (cfg.triangles _ hi)
      (cfg.sub _ hi hp) (cfg.legal _ hi _ hp) (cfg.legal _ hj _ hq) (ht _ hi) (ht _ hj)
      (hs _ hi) (hs _ hj) heq⟩
  rintro ⟨e,e'⟩ hu ⟨g,g'⟩ hu' hfg
  obtain ⟨he,he',_⟩ := eq_mem.mp hu
  obtain ⟨hg,hg',_⟩ := eq_mem.mp hu'
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj hfg
  exact Prod.ext (hi he hg h₁) (hi he' hg' h₂)

end Sample

end Observers

end Directions
