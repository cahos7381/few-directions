module

public import Lift30.Background.Orders.Torsion
public import Lift30.Background.Structure.StableSources
public import Lift30.Background.Orders.SharedLimit

/-!
# Direction overlaps for vertices in independently phased layers
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Duo

open Third LinearBound Directions.Torsion Chord Trim

variable {A B T : Finset ℂ} {p q u v z : ℂ} {h : ℕ}

structure Arc (A : Finset ℂ) (h : ℕ) : Prop where
  pos : 0 < h
  phase : ∃ u, ‖u‖ = 1 ∧ A ⊆ layer h u

theorem Arc.unit (a : Arc A h) {x : ℂ} (hx : x ∈ A) : ‖x‖ = 1 := by
  obtain ⟨u,hu,hs⟩ := a.phase
  exact layer_unit a.pos hu (hs hx)

theorem Arc.side (a : Arc A h) (hs : T ⊆ A) : Arc T h := by
  obtain ⟨u,hu,ha⟩ := a.phase
  exact ⟨a.pos,u,hu,hs.trans ha⟩

theorem Arc.twice (a : Arc A h) : Arc (both A) (2*h) := by
  obtain ⟨u,hu,ha⟩ := a.phase
  have hh : 0 < 2*h := by have := a.pos;omega
  have e := even_two_mul h
  refine ⟨hh,u,hu,?_⟩
  intro x hx
  have ho (x) (hx : x ∈ A) : x^(2*h) = u^(2*h) := by
    rw [mul_comm 2,pow_mul,pow_mul,(mem_layer a.pos (unit_ne hu)).mp (ha hx)]
  rw [mem_layer hh (unit_ne hu)]
  rcases mem_both.mp hx with hx|hx
  · exact ho x hx
  rw [←e.neg_pow,ho _ hx]

theorem Arc.double (a : Arc A h) : Arc A (2*h) := a.twice.side subset_union_left

theorem Arc.squares (a : Arc A h) : Arc (A.image (· ^ 2)) h := by
  obtain ⟨u,hu,hs⟩ := a.phase
  have hv : ‖u^2‖ = 1 := by rw [norm_pow,hu,one_pow]
  refine ⟨a.pos,u^2,hv,image_subset_iff.mpr ?_⟩
  intro x hx
  rw [mem_layer a.pos (unit_ne hv),←pow_mul,mul_comm 2 h,pow_mul,
    (mem_layer a.pos (unit_ne hu)).mp (hs hx),←pow_mul,mul_comm h,pow_mul]

theorem Arc.scaled (a : Arc A h) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x ∈ A, c*x ∈ roots h := by
  obtain ⟨u,hu,hs⟩ := a.phase
  have hn := unit_ne hu
  refine ⟨u⁻¹,inv_ne_zero hn,?_⟩
  intro x hx
  obtain ⟨w,hw,rfl⟩ := mem_image.mp (hs hx)
  rwa [inv_mul_cancel_left₀ hn]

theorem Arc.arcs {ι : Type*} {S : Finset ι} {x y : ι → ℂ}
    (a : Arc A h) (b : Arc B h)
    (hx : ∀ i ∈ S, x i ∈ A) (hy : ∀ i ∈ S, y i ∈ B) : Arcs S x y h := by
  obtain ⟨u,hu,hs⟩ := a.scaled
  obtain ⟨v,hv,ht⟩ := b.scaled
  exact ⟨fun i hi => a.unit (hx i hi),fun i hi => b.unit (hy i hi),
    u,v,hu,hv,fun i hi => ⟨hs _ (hx i hi),ht _ (hy i hi)⟩⟩

theorem Arc.pencil (a : Arc A h) (b : Arc B h) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) :
    (A.filter fun x => partner p x ∈ B).card ≤ 18 := by
  let S := A.filter fun x => partner p x ∈ B
  let F : Form := ⟨conj p,-1,1,-p⟩
  have hf : F.Proper := by
    change conj p * -p ≠ -1*1
    rw [mul_neg,mul_one,Ne,neg_inj,mul_comm]
    exact Polar.off ho
  have hm : F.Mixed := ⟨Or.inr (neg_ne_zero.mpr hp),Or.inr one_ne_zero⟩
  have ar : Arcs S id (partner p) h := a.arcs b (fun _ hx => (mem_filter.mp hx).1)
    (fun _ hx => (mem_filter.mp hx).2)
  have hh (x) (hx : x ∈ S) : F.Holds x (partner p x) := by
    have he := through_partner (a.unit (mem_filter.mp hx).1) ho
    unfold Through at he
    simp only [Form.Holds,F]
    linear_combination he
  refine Form.bound a.pos Function.injective_id.injOn ?_ ar hf hm hh
  intro x hx y hy e
  have he := hh y hy
  rw [←e] at he
  exact hf.inject (hh _ hx) he

theorem Arc.old (a : Arc A h) (b : Arc B h) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) :
    (A.image (fan p) ∩ B).card ≤ 18 := by
  obtain ⟨u,hu,hA⟩ := a.phase
  obtain ⟨v,hv,hB⟩ := b.phase
  let w := -v/u
  have hw : ‖w‖ = 1 := by unfold w;rw [norm_div,norm_neg,hu,hv,div_one]
  have hsub : A.image (fan p) ∩ B ⊆
      (A.filter fun x => partner p x ∈ layer h w).image (fan p) := by
    intro d hd
    obtain ⟨hd,hm⟩ := mem_inter.mp hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    refine mem_image_of_mem _ (mem_filter.mpr ⟨hx,?_⟩)
    rw [mem_layer a.pos (unit_ne hw)]
    unfold partner w
    rw [div_pow,div_pow,(mem_layer a.pos (unit_ne hu)).mp (hA hx),←neg_one_mul,
      ←neg_one_mul v,mul_pow,mul_pow,(mem_layer a.pos (unit_ne hv)).mp (hB hm)]
  exact ((card_le_card hsub).trans card_image_le).trans
    (a.pencil ⟨a.pos,w,hw,Subset.refl _⟩ hp ho)

theorem Arc.matches (a : Arc A h) (b : Arc B h)
    (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) (hq : q ≠ 0) (ho' : ‖q‖ ≠ 1) (hne : p^2 ≠ q^2) :
    (A.image (fan p) ∩ B.image (fan q)).card ≤ 56 := by
  let T := A.image (fan p) ∩ B.image (fan q)
  choose! x hx using fun d (hd : d ∈ T) => mem_image.mp (mem_inter.mp hd).1
  choose! y hy using fun d (hd : d ∈ T) => mem_image.mp (mem_inter.mp hd).2
  have ar := a.arcs (x := x) (y := y) (S := T) b
    (fun d hd => (hx d hd).1) (fun d hd => (hy d hd).1)
  refine matching a.pos ar ?_ ?_ hp ho hq ho' hne (fun d hd =>
    (hx d hd).2.trans (hy d hd).2.symm)
  · intro i hi j hj e
    exact (hx i hi).2.symm.trans ((congrArg (fan p) e).trans (hx j hj).2)
  intro i hi j hj e
  exact (hy i hi).2.symm.trans ((congrArg (fan q) e).trans (hy j hj).2)

theorem Arc.lower (a : Arc A h) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) :
    A.card ≤ (A.image (fan p)).card + 18 := by
  let S := A.filter fun x => partner p x ∉ A
  have hs := card_filter_add_card_filter_not (s := A) (fun x => partner p x ∈ A)
  have hc := a.pencil a hp ho
  have h₀ (x) (hx : x ∈ S) : p ≠ x := fun e => ho (e.symm ▸ a.unit (mem_filter.mp hx).1)
  have hi : Set.InjOn (fan p) ↑S := by
    intro x hx y hy e
    by_contra hn
    have hu := a.unit (mem_filter.mp hx).1
    have hv := a.unit (mem_filter.mp hy).1
    have h₁ := fan_chord (h₀ _ hx) (h₀ _ hy) hn e
    rw [code_chord hv hu (Ne.symm hn)] at h₁
    have he : partner p x = y := by
      rw [partner,h₁,neg_neg,mul_div_cancel_right₀ _ (unit_ne hu)]
    exact (mem_filter.mp hx).2 (he.symm ▸ (mem_filter.mp hy).1)
  have hl := card_le_card (image_mono (fan p) (show S ⊆ A from filter_subset ..))
  rw [card_image_of_injOn hi] at hl
  unfold S at hl
  omega

end Duo

end Directions
