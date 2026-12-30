module

public import Addenda.Angles.AngleRayBinary

/-!
# A flexible table admits continuum many values beyond every rational grid
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleRay

open scoped Classical
open Matrix
variable {n m k h r : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {u v w : Fin n → ℤ} {s t : Finset (Fin n)}
variable {ι : Type} {R : ι → Fin n → ℝ} {b : ι → ℝ} {B : Finset ι}
    {x y d : Fin n → ℝ}
open AngleGrid

open Cardinal
variable {a i : ι} {f g : ι → ℝ}

def lattice : Set ℝ := Set.range fun p : ℕ × ℤ => (p.2:ℝ)/p.1

def values (a : ι) (f : ι → ℝ) (i : ι) := {x : ℝ | x∉lattice ∧
  ∃ g,normalized a g ∧ comparisons f g ∧ g i=x}

theorem lattice_count : lattice.Countable := Set.countable_range _

theorem blend_injective (he : f i≠g i) : Function.Injective (fun c : ℝ => blend c f g i) := by
  intro c d h
  dsimp only [blend] at h
  apply mul_right_cancel₀ (sub_ne_zero.mpr he)
  linarith

theorem many_values (hf : normalized a f) (hg : normalized a g)
    (hr : relax f g) (he : f i≠g i) : Cardinal.mk (values a f i)=𝔠 := by
  let V := values a f i
  have hu : Cardinal.mk V≤𝔠 := (mk_set_le _).trans mk_real.le
  refine le_antisymm hu ?_
  let T : Set ℝ := V ∪ lattice
  have hh (c : Set.Ioo (0:ℝ) 1) : blend c.val f g i∈T := by
    by_cases ht : blend c.val f g i∈lattice
    · exact .inr ht
    obtain ⟨hn,hc⟩ := blend_model hf hg.1 c.property.1.le c.property.2 hr
    exact .inl ⟨ht,_,hn,hc,rfl⟩
  have hi : 𝔠≤Cardinal.mk T := by
    rw [←mk_Ioo_real (show (0:ℝ)<1 by norm_num)]
    refine mk_le_of_injective (f:=fun c : Set.Ioo (0:ℝ) 1 => (⟨_,hh c⟩ : T)) ?_
    exact fun c d h => Subtype.ext (blend_injective he (congrArg Subtype.val h))
  have hz : Cardinal.mk lattice≤ℵ₀ := mk_le_aleph0_iff.mpr lattice_count
  by_contra! h
  exact (add_lt_of_lt aleph0_lt_continuum.le h (hz.trans_lt aleph0_lt_continuum)).not_ge
    (hi.trans (mk_union_le V lattice))

theorem mobile.many (h : mobile a f) (hf : normalized a f) :
    ∃ i,Cardinal.mk (values a f i)=𝔠 := by
  obtain ⟨g,hg,hc,hn⟩ := h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (Ne.symm hn)
  exact ⟨_,many_values hf hg (relaxed hc) hi⟩

theorem nonmesh [Fintype ι] (hf : normalized a f) (hi : f i∉lattice) : mobile a f := by
  by_contra h
  obtain ⟨N,_,_,z,rfl⟩ := fixed hf h
  exact hi ⟨(N,z i),rfl⟩

theorem mobile.congr (hm : mobile a f) (hf : normalized a f) (h : comparisons f g) :
    mobile a g := by
  obtain ⟨k,hk,hh,he⟩ := hm.alt hf g
  exact ⟨_,hk,compose_eq (reflect_eq h) hh,he⟩

theorem mobile_free [Fintype ι] (hf : normalized a f) :
    mobile a f ↔ ∃ g,normalized a g ∧ ordered f g ∧ ∃ i,g i∉lattice := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := h.many hf
    have hn : Cardinal.mk (values a f i)≠0 := hi.trans_ne continuum_ne_zero
    obtain ⟨x,hx,g,hg,hc,rfl⟩ := Set.nonempty_coe_sort.mp (mk_ne_zero_iff.mp hn)
    exact ⟨_,hg,hc.ordered hf hg,i,hx⟩
  rintro ⟨g,hg,hc,i,hi⟩
  exact (nonmesh hg hi).congr hg (reflect_eq ((ordered.iff_compare hf hg).mp hc))

theorem fixed_mesh [Fintype ι] (hf : normalized a f) (hh : ¬mobile a f) :
    ∃ N∈meshes a f,N≤tinyCost (Fintype.card ι) := by
  obtain ⟨N,hN,hb,z,hz⟩ := fixed hf hh
  exact ⟨N,⟨hN,z,hz ▸ hf,by rw [←hz];exact fun _ _ _ _ => Iff.rfl⟩,hb⟩

theorem second_eq (n : ℕ) : secondCost n=(n+1)*2^(n-1) := by
  unfold secondCost ceilingSize tinyCost;ring

end AngleRay

end Directions
