module

public import Addenda.Configurations.Bands28Bits

/-!
# Phase sets with at least two missing products in a small polygon
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}

variable {W H U V : Finset ℂ} {B : Finset (Finset ℂ)} {q : ℕ}

theorem two_missing (hu : UnitSet W) (ha : a≠0) (hb : b≠0) (hne : a≠b)
    (hw : ∀ x∈W, a/x∈W) (hw' : ∀ x∈W, b/x∈W)
    (hs : ∀ X∈B, X⊆W ∧ X.card=k ∧ a∉X*X ∧ b∉X*X) :
    B.card≤(W.card.choose (W.card-2*k))^2 * 2^(W.card/3) := by
  let D := W.powersetCard (W.card-2*k)
  let f := fun p : Finset ℂ × Finset ℂ =>
    B.filter fun X => defect W X a=p.1 ∧ defect W X b=p.2
  have hsub : B⊆(D ×ˢ D).biUnion f := by
    intro X hx
    obtain ⟨hs,hc,h₁,h₂⟩ := hs X hx
    exact mem_biUnion.mpr ⟨(defect W X a,defect W X b),
      mem_product.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset,
        by rw [defect_size hu hs ha hw h₁,hc]⟩,
        mem_powersetCard.mpr ⟨sdiff_subset,by rw [defect_size hu hs hb hw' h₂,hc]⟩⟩,
        mem_filter.mpr ⟨hx,rfl,rfl⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [pow_two,←card_powersetCard,←card_product,←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro p _
  have hf : ∀ X∈f p, Record W p.1 p.2 a b X := by
    intro X hx
    obtain ⟨hx,h₁,h₂⟩ := mem_filter.mp hx
    obtain ⟨hs,_,h₃,h₄⟩ := hs _ hx
    exact ⟨hs,h₃,h₄,h₁,h₂⟩
  exact record_count hu ha hb hne hf fun X hx Y hy z hz =>
    iff_of_false (fun h => hz ((hf _ hx).sub h)) (fun h => hz ((hf _ hy).sub h))

theorem square_layer (hq : 0<q) (hx : x≠0)
    (ha : a∈layer q (x^2)) : ∀ z∈layer q x, a/z∈layer q x := by
  intro z hz
  rw [mem_layer hq hx,div_pow,(mem_layer hq hx).mp hz,
      (mem_layer hq (pow_ne_zero _ hx)).mp ha,←pow_mul,mul_comm 2,pow_mul,
      pow_two,mul_div_cancel_right₀ _ (pow_ne_zero _ hx)]

theorem layer_ratio (hq : 0<q) (ht : T/T⊆roots q) (hx : x∈T) (hn : x≠0) :
    T⊆layer q x := by
  intro z hz
  have he := (mem_roots hq).mp (ht (div_mem_div hz hx))
  rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ hn)] at he
  exact (mem_layer hq hn).mpr he

theorem Solution.into_layer (s : Solution X T) (hq : 0<q) (ht : T/T⊆roots q)
    (hx : x∈X) : X⊆layer q x := by
  have hn := unit_ne (s.unit _ hx)
  apply layer_ratio hq _ hx hn
  intro c hc
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_div.mp hc
  have hl := ht (div_mem_div (s.labels.subset (mul_mem_mul hu hx))
    (s.labels.subset (mul_mem_mul hv hx)))
  rwa [mul_div_mul_right _ _ hn] at hl

theorem layer_anchored (ht : UnitSet T) (hk : 2*k=T.card+1) (hq : 2*k<q)
    (hd : T/T⊆roots q) (hx : x∈Phase.lift 2 T) :
    ((catalogue T).filter fun X => x∈X).card≤(q.choose (q-2*k))^2 * 2^(q/3) := by
  have hp : 0<q := by omega
  have hu := ht.lifted (by decide : 0<2) _ hx
  have hn := unit_ne hu
  have hu' : ‖x^2‖=1 := by rw [norm_pow,hu,one_pow]
  have hs := layer_ratio hp hd ((mem_lift (by decide : 0<2)).mp hx) (pow_ne_zero 2 hn)
  have hc : 1<(layer q (x^2)\T).card := by
    rw [card_sdiff_of_subset hs,card_layer hp (pow_ne_zero _ hn)];omega
  obtain ⟨a,ha,b,hb,he⟩ := one_lt_card.mp hc
  obtain ⟨ha,ha'⟩ := mem_sdiff.mp ha
  obtain ⟨hb,hb'⟩ := mem_sdiff.mp hb
  apply le_trans _ (le_of_eq (show ((layer q x).card.choose ((layer q x).card-2*k))^2 *
    2^((layer q x).card/3) = _ by rw [card_layer hp hn]))
  apply two_missing (fun _ hz => layer_unit hp hu hz)
    (unit_ne (layer_unit hp hu' ha)) (unit_ne (layer_unit hp hu' hb)) he
    (square_layer hp hn ha) (square_layer hp hn hb)
  intro X hX
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hX
  have s := (in_catalogue ht (by exact ⟨k-1,by omega⟩)).mp h₁
  have := s.width
  exact ⟨s.into_layer hp hd h₂,by omega,by rwa [s.labels],by rwa [s.labels]⟩

theorem near (ht : UnitSet T) (hk : 2*k=T.card+1) (hq : 2*k<q)
    (hd : T/T⊆roots q) :
    (catalogue T).card≤(2*T.card)*((q.choose (q-2*k))^2 * 2^(q/3)) := by
  let D := Phase.lift 2 T
  let f := fun z : ℂ => (catalogue T).filter fun X => z∈X
  have hsub : catalogue T⊆D.biUnion f := by
    intro X hx
    have s := (in_catalogue ht (by exact ⟨k-1,by omega⟩)).mp hx
    obtain ⟨z,hz⟩ := card_pos.mp (show 0<X.card by have := s.width;omega)
    have hv : X⊆D := (mem_powersetCard.mp (mem_filter.mp hx).1).1
    exact mem_biUnion.mpr ⟨z,hv hz,mem_filter.mpr ⟨hx,hz⟩⟩
  have he : D.card=2*T.card := by unfold D;rw [card_lift (by decide : 0<2) ht,mul_comm]
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [←he,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun _ hx => layer_anchored ht hk hq hd hx

end Bands
end Directions
