module

public import Directions.NearMinimum.ObservationExpansion

/-!
# Short observations for arbitrary lists of triangles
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
    {D : Finset ℝ} {Z : Finset Direction} {A b₀ H₀ : ℕ}
namespace Sample
variable (cfg : Sample P I T V)
include cfg

theorem short_at (hsep : Set.InjOn re ↑P) (D : Finset ℝ) (hp : p ∈ P) (hl : 0<L)
    (hh : Local I T p h) :
    ∃ J : Finset ℕ, J.card ≤ (1+D.card/L)*h ∧ ∀ i ∈ I, i ∉ J →
      p ∉ (T i).pts → (∀ x ∈ (T i).pts, slope p x ∈ D) → (T i).slopes p ∈ closeSet D L := by
  obtain ⟨Z,hz,hw⟩ := separators D hl
  let J := cutRows I T (Views.vertical p) ∪ Z.biUnion fun w => cutRows I T (pencil p w)
  refine ⟨J,?_,?_⟩
  · rw [add_mul,one_mul]
    apply le_trans (card_union_le ..)
    refine Nat.add_le_add (hh _ (by rw [vertical_at,sub_self])) (card_biUnion_le.trans ?_)
    apply le_trans _ (Nat.mul_le_mul_right h hz)
    exact sum_le_card_nsmul _ _ _ (fun w _ => hh _ (by simp [Views.pencil,Form.eval]))
  intro i hi hn ho hm
  have hs (x : ℂ) (hx : x ∈ (T i).pts) : p.re ≠ x.re :=
    fun he => ho ((hsep hp (Tri.mem (cfg.triangles _ hi) hx) he).symm ▸ hx)
  have he (x y : ℂ) (hx : x ∈ (T i).pts) (hy : y ∈ (T i).pts) :
      groupIndex D L (slope p x) = groupIndex D L (slope p y) := by
    by_contra hn'
    apply hn
    rcases pencil_cut hw (hs _ hx) (hs _ hy) (hm _ hx) (hm _ hy) hn' with h|⟨w,hw,h⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,x,hx,y,hy,h⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨w,hw,mem_filter.mpr ⟨hi,x,hx,y,hy,h⟩⟩)
  have hx : (T i).a ∈ (T i).pts := by simp [Tri.pts]
  have hy : (T i).b ∈ (T i).pts := by simp [Tri.pts]
  have hz : (T i).c ∈ (T i).pts := by simp [Tri.pts]
  have ht : ∀ j ∈ ({i} : Finset ℕ), (T j).Proper P := by
    simpa using cfg.triangles i hi
  let row : Diagram P {i} := ⟨cfg.gen,hsep,T,ht,by simp,by simp⟩
  have hd := row.good (mem_singleton_self i) hp ho
  exact Blocks.mem_triples.mpr ⟨⟨hm _ hx,hm _ hy,hm _ hz⟩,he _ _ hy hx,he _ _ hz hx,
    hd.1,hd.2.1,hd.2.2.1⟩

theorem enough (hsep : Set.InjOn re ↑P) (hl : 0<L)
    (hc : ∀ i ∈ I, ∀ p ∈ V i, ∀ x ∈ (T i).pts, slope p x ∈ D)
    (hh : Stabbing I T P h) :
    mass I V ≤ mass I (nearby D V T L) + (1+D.card/L)*(h*P.card) := by
  obtain ⟨wgt,hw,hs⟩ := hh
  choose! J hj hj' using (fun (p : ℂ) (hp : p ∈ P) => cfg.short_at hsep D hp hl (hw _ hp))
  let bad := fun i => P.filter fun p => i ∈ J p
  have hcard (i) (hi : i ∈ I) : (V i).card ≤ (nearby D V T L i).card + (bad i).card := by
    have hsub : V i ⊆ nearby D V T L i ∪ bad i := by
      intro p hp
      by_cases hm : i ∈ J p
      · exact mem_union_right _ (mem_filter.mpr ⟨cfg.sub i hi hp,hm⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨hp,hj' _ (cfg.sub i hi hp) i hi hm
        (cfg.legal i hi p hp) (hc i hi p hp)⟩)
    exact (card_le_card hsub).trans (card_union_le ..)
  have ht := sum_le_sum hcard
  rw [sum_add_distrib] at ht
  apply ht.trans
  apply Nat.add_le_add_left
  apply le_trans _ (Nat.mul_le_mul_left _ hs)
  have he (i) (_ : i ∈ I) : (bad i).card = ∑ p ∈ P, if i ∈ J p then 1 else 0 := by
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
  rw [sum_congr rfl he,sum_comm,mul_sum]
  apply sum_le_sum
  intro p hp
  rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
  exact (card_le_card (show (I.filter fun i => i ∈ J p) ⊆ J p from
    fun _ hi => (mem_filter.mp hi).2)).trans (hj _ hp)


end Sample

end Observers

end Directions
