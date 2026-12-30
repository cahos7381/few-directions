module

public import Addenda.Limits.FreeScalar

/-!
# Independent four-sets give new axes and no unavailable contact
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Generic

open Atoms Frequency Tangencies
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}
variable {D : ℂ → ℤ} {s : ℂ → ℂ}

theorem start_chart (g : Ref h conductor p Y (productOf Y)) (Q : Independent Y) (b : Tile h p X r W) :
    ∃ L, Setup h p Y X r W L := by
  obtain ⟨u,hu,L,hl⟩ := lift g b
  exact ⟨L,g,b,Q,u,hu,hl⟩

theorem outside (g : Ref h conductor p Y (productOf Y)) (Q : Independent Y) (hv : Even h) :
    p ∉ roots h := by
  intro hp
  obtain ⟨_,ha⟩ := start_chart g Q (single g.pos hv hp)
  have := ha.four.1
  simp at this

theorem never (g : Ref h conductor p Y (productOf Y)) (Q : Independent Y) (hv : Even h) :
    blocked h p = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hxr,u,hu,ho,rfl,ht,y,hy,z,hz,hn,hs⟩ := mem_filter.mp hx
  have h₁ := roots_unit g.pos hxr
  have hm := Moving.neg_root g.pos hv hy
  have hn' := Moving.neg_root g.pos hv hz
  have hp := outside g Q hv
  have b := Tangencies.make g.pos hv hp (code_norm hu) hxr hm hn'
    (tangent_diff ho h₁ ht hn hs) (tangent_diff ho h₁ ht hn.symm hs.swap)
    (by rw [←neg_add,neg_ne_zero];exact not_diameter g.pos hu hp hy hs) (repeated hu ht hs)
  have ht' : ({x,-y,-z} : Finset ℂ) ⊆ roots h := insert_subset hxr
    (insert_subset hm (singleton_subset_iff.mpr hn'))
  have hr : x^2 * -y * -z ∈ roots h := by
    rw [pow_two]
    exact mul_mem_roots g.pos (mul_mem_roots g.pos (mul_mem_roots g.pos hxr hxr) hm) hn'
  obtain ⟨_,ha⟩ := start_chart g Q (weighted ht' hr b)
  have := ha.four.1
  have := b.size
  omega

theorem marked (Q : Independent Y) (hh : 0 < h) (hy : Y ⊆ roots h) :
    axis Y ≠ 0 ∧ Ref h conductor (code (axis Y)) Y (productOf Y) := by
  have hs := Q.size
  have hu : Phase.UnitSet Y := fun _ hx => roots_unit hh (hy hx)
  have hn : axis Y ≠ 0 := by
    rw [Ne,axis_zero hu hs]
    intro he
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<Y.card by omega)
    have hv : (-x)^conductor=x^conductor := (show Even conductor by decide).neg_pow _
    have ht := Q.inj hh hy hx (he x hx) hv
    exact unit_ne (hu x hx) (neg_eq_self.mp ht)
  refine ⟨hn,hh,by decide,hy,products hh hy,by rw [hs];exact full_cover,?_,
    Q.nonzero (by decide) hh hy (Subset.refl _) (card_pos.mp (by omega))⟩
  obtain ⟨r,hr,hr'⟩ := order_axis hs
  obtain ⟨hs',ht',hX⟩ := parts hs hr
  rw [moment_four hu hs hX,vertex_iff (hu _ (mem_offDiag.mp hs').1)
    (hu _ (mem_offDiag.mp hs').2.1) (hu _ (mem_offDiag.mp ht').1) (hu _ (mem_offDiag.mp ht').2.1)
    (mem_offDiag.mp hs').2.2 (mem_offDiag.mp ht').2.2 hn,←hr']
  simp [det,mul_comm]

end Generic

end Trace

end Directions
