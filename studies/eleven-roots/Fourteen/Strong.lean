/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.Frame
public import Fourteen.Table
public import Fourteen.Score

/-!
# Extending a match that contains a specified triple
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen.Packing

open _root_.Fourteen.Torsion Chord

variable {i j : Fin 5} {r : Fin 4} {w : ℂ} {U : Finset ℂ} {F G : Form}
  {f : ℂ → ℂ} {a b c x y z : ℕ}

theorem frame_action (hw : IsPrimitiveRoot w 60) (hf : F.Proper)
    (hr : r ≠ 0) (ho : ok (pin i r) (mate i r) x y z = true)
    (hx : F.Holds (w^pin i r) (w^x)) (hy : F.Holds (w^rev (pin i r)) (w^y))
    (hz : F.Holds (w^mate i r) (w^z)) : Carries F (model w i) (model w i) := by
  obtain ⟨f,hf',hp,hi,hj⟩ := witnessed hw ho
  obtain ⟨G,hg,he⟩ := hf'.graph
  have h : arm i r ⊆ labels i := (arm_data i r hr).2.1.trans (arm_data i r hr).1
  have h₀ {a} (ha : a ∈ arm i r) : w^a ∈ model w i :=
    mem_image_of_mem _ (h ha)
  have hs : Set.InjOn (fun k => w^k) (arm i r : Set ℕ) := by
    intro x hx y hy hxy
    exact hw.pow_inj (labels_range i x (h hx)) (labels_range i y (h hy)) hxy
  have ht : Set.InjOn (fun k => f (w^k)) (arm i r : Set ℕ) :=
    fun _ hx _ hy hxy => hs hx hy (hf'.inj (h₀ hx) (h₀ hy) hxy)
  have hh : ∀ k ∈ arm i r, F.Holds (w^k) (f (w^k)) := by
    intro k hk
    simp only [arm,mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl|rfl
    · rwa [hp]
    · rwa [hi]
    rwa [hj]
  have hm := Form.compare hs ht hg.top (by rw [arm_card _ _ hr]; decide) hh
    (fun _ hk => he _ (h₀ hk))
  exact ⟨hf,rfl,fun t ht => ⟨f t,hf'.closed t ht,hm _ _ (he _ ht)⟩⟩

theorem frame_matches (hw : IsPrimitiveRoot w 60) (hf : F.Proper)
    (hr : r ≠ 0) (hu : U ⊆ model w i) (hc : 10 ≤ U.card)
    (he : ∀ u ∈ U, ∃ v ∈ model w j, F.Holds u v)
    (hs : ∀ t ∈ arm i r, w^t ∈ U) : Carries F (model w i) (model w j) := by
  have h {t} (ht : w^t ∈ U) : ∃ v ∈ labels j, F.Holds (w^t) (w^v) := by
    obtain ⟨l,hl,he⟩ := he _ ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hl
    exact ⟨v,hv,he⟩
  have hp : pin i r ∈ arm i r := by simp [arm]
  have hb : rev (pin i r) ∈ arm i r := by simp [arm]
  have hd : mate i r ∈ arm i r := by simp [arm]
  obtain ⟨x,hx,hx'⟩ := h (hs _ hp)
  obtain ⟨y,hy,hy'⟩ := h (hs _ hb)
  obtain ⟨z,hz,hz'⟩ := h (hs _ hd)
  obtain ⟨h₁,h₂,_,_,huv,huw,hvw⟩ := arm_data i r hr
  have hl {a} (ha : a ∈ arm i r) := labels_range i a (h₁ (h₂ ha))
  have hn {a b x y : ℕ} (ha : a ∈ arm i r) (hb : b ∈ arm i r)
      (hc : a ≠ b) (hx : F.Holds (w^a) (w^x)) (hy : F.Holds (w^b) (w^y)) : x ≠ y := by
    rintro rfl
    exact hc (hw.pow_inj (hl ha) (hl hb) (hf.inject hx hy))
  have hxy := hn hp hb huv hx' hy'
  have hxz := hn hp hd huw hx' hz'
  have hyz := hn hb hd hvw hy' hz'
  have hl' {a} (ha : a ∈ labels j) := labels_range j a ha
  have bound := hc.trans ((pre_big hu).trans
    (score_bound (x := x) (y := y) (z := z) (j := j) hr (pre_subset w i U) (by
      intro t ht
      obtain ⟨ht,ht'⟩ := mem_filter.mp ht
      obtain ⟨v,hv,hv'⟩ := h ht'
      exact ⟨v,hv,key_preserved hw hf hx' hy' hz' hv' hvw hyz (hl hp) (hl hb)
        (hl hd) (labels_range _ _ ht) (hl' hx) (hl' hy) (hl' hz) (hl' hv)⟩)))
  obtain ⟨rfl,ho⟩ := finite_test i j r hr hx hy hz hxy hxz hyz bound
  exact frame_action hw hf hr ho hx' hy' hz'

end Fourteen.Packing
