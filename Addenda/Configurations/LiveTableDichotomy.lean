module

public import Addenda.Configurations.LiveTableSize

/-!
# Every labelled sweep has finitely many classes or continuum many nonpolygonic ones
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Ranging

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid AngleRay Turn.Copy Cardinal
variable {P Q A S T : Finset ℂ} {x y z w g c s t u v : ℂ}
    {n m i j k l N J : ℕ} {F L : PlaneMap} {U V : ℂ → ℂ} {D : ℝ → ℝ}
    {ι : Type} {a : ι} {f h : ι → ℝ}


theorem chain {E : ℝ → ℝ} (o : Copy.Trace P U D) (p : Copy.Trace (P.image U) V E) :
    Copy.Trace P (V ∘ U) (E ∘ D) := by
  refine ⟨⟨o.old,by rw [←image_image];exact p.new,
    p.inj.comp o.inj (fun _ hx => mem_image_of_mem _ hx),p.inc.comp o.inc ?_,?_⟩,?_⟩
  · intro a ha
    rw [o.slopes]
    exact mem_image_of_mem _ ha
  · intro x hx y hy hn
    simp only [Function.comp_apply]
    rw [p.edge _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy) (o.ne hx hy hn),
      o.edge _ hx _ hy hn]
  intro x hx y hy
  exact Iff.trans (o.left x hx y hy)
    (p.left _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy))

theorem extend_family (o : Copy.Trace P U D) : escaping (P.image U)⊆escaping P := by
  rintro _ ⟨V,E,p,he,hf,rfl⟩
  refine ⟨_,_,chain o p,?_,?_,?_⟩ <;> rw [←image_image] <;> assumption

def limited (P : Finset ℂ) :=
  ∀ U D,Copy.Trace P U D → OnEllipse (P.image U) → short (P.image U)

theorem limited.finite (h : limited P) : (realizations P).Finite := by
  let B := (range (tinyCost P.card+1)).biUnion (Moduli.host P.card (lines P).card)
  refine (finite_toSet B).subset ?_
  rintro _ ⟨G,D,o,he,rfl⟩
  obtain ⟨N,_,hb,hf⟩ := h G D o he
  have hc := card_image_of_injOn o.inj
  rw [hc] at hb
  exact mem_biUnion.mpr ⟨N,mem_range.mpr (by omega),Moduli.mem_host hf hc o.count⟩

theorem enough (hn : 5≤P.card) (hh : ¬limited P) : crowded P := by
  unfold limited at hh
  push Not at hh
  obtain ⟨G,D,o,he,hf⟩ := hh
  have hn' : 5≤(P.image G).card := by rwa [card_image_of_injOn o.inj]
  exact size_iff.mpr ((size_iff.mp (size he o.new.sep hn' hf)).trans
    (mk_le_mk_of_subset (extend_family o)))

theorem crowded.infinite (h : crowded P) : (realizations P).Infinite := by
  intro hf
  have hb : Cardinal.mk (realizations P)≤ℵ₀ := mk_le_aleph0_iff.mpr hf.countable
  exact aleph0_lt_continuum.not_ge (h.2 ▸ hb)

theorem finite_iff (hn : 5≤P.card) : (realizations P).Finite ↔ limited P :=
  ⟨fun h => by_contra fun hh => (enough hn hh).infinite h,limited.finite⟩

theorem infinite_iff (hn : 5≤P.card) : (realizations P).Infinite ↔ crowded P :=
  ⟨fun h => enough hn (fun hh => h hh.finite),crowded.infinite⟩

theorem escaping_iff (hn : 5≤P.card) : (escaping P).Nonempty ↔ crowded P := by
  constructor
  · rintro ⟨_,G,D,o,he,hf,_⟩
    apply enough hn
    intro h
    obtain ⟨N,hN,_,hv⟩ := h G D o he
    exact hf _ hN hv
  intro h
  exact Set.nonempty_coe_sort.mp (mk_ne_zero_iff.mp (h.1.trans_ne continuum_ne_zero))

theorem finite_bound (hn : 5≤P.card) (hf : (realizations P).Finite) (o : Copy.Trace P U D)
    (h : ExactOrder (P.image U) N) : N≤2^(P.card-1) := by
  obtain ⟨J,hJ,hb,hc⟩ := (finite_iff hn).mp hf U D o (h.fits.ellipse h.1)
  rw [card_image_of_injOn o.inj] at hb
  exact (h.min hJ hc).trans hb

end Turn.Ranging

end Directions
