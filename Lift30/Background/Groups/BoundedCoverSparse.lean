module

public import Lift30.Background.Groups.BoundedCoverDispersion

/-!
# Outside charges need only small quotients and tangent coverage
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure.Cover

open scoped Classical Pointwise
open Energy Incidence CompleteViews.Rates
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B : Finset G} {x y z : G}
  {k a b n m N u v w h t : ℕ}
variable {c d p q : G} {l i j : ℕ}
variable {H X Y U V : Finset G}
structure Sparse (A : Finset G) : Prop where
  small : Small A
  tangent : ∀ x∈A, x*x∈restricted A

theorem Sparse.requires_partner (f : Sparse A) (hx : x∈endpoints A c)
    (he : x*x∉restricted (single A c)) : ∃ y∈single A c, c/x*y=x*x := by
  have hh (y z : G) (hy : y∈paired A c) (hz : z∈A) (hn : y≠z) (ht : y*z=x*x) :
      ∃ w∈single A c, c/x*w=x*x := by
    have hv := f.small.partner hx hy hz hn ht
    have hu : z∉paired A c := by
      intro hg
      have := f.small.partner hx hg (paired_mem.mp hy).1 hn.symm ((mul_comm ..).trans ht)
      exact hn (hv.trans this.symm)
    exact ⟨z,mem_sdiff.mpr ⟨hz,hu⟩,hv ▸ ht⟩
  obtain ⟨y,hy,z,hz,hn,ht⟩ := mem_restricted.mp (f.tangent _ (paired_mem.mp (mate_mem.mp hx).1).1)
  by_cases h : y∈paired A c
  · exact hh y z h hz hn ht
  by_cases h' : z∈paired A c
  · exact hh z y h' hy hn.symm ((mul_comm ..).trans ht)
  exact (he (mem_restricted.mpr ⟨y,mem_sdiff.mpr ⟨hy,h⟩,z,mem_sdiff.mpr ⟨hz,h'⟩,hn,ht⟩)).elim

theorem Sparse.alternative (f : Sparse A) (hx : x∈endpoints A c) :
    x*x∈restricted (single A c) ∨ (c/x)*(c/x)∈restricted (single A c) := by
  by_contra! h
  obtain ⟨y,hy,he⟩ := f.requires_partner hx h.1
  obtain ⟨z,hz,ht⟩ := f.requires_partner (reflect_mem hx) h.2
  rw [div_div_cancel] at ht
  have hv : c*(y*z)=c*c := by
    calc
      _ = (c/x*y)*(x*z) := by rw [mul_mul_mul_comm (c/x),div_mul_cancel]
      _ = _ := by rw [he,ht,mul_mul_mul_comm x x,mul_div_cancel]
  have hw := mul_left_cancel hv
  have : c/y=z := div_eq_iff_eq_mul.mpr (hw.symm.trans (mul_comm ..))
  exact (mem_sdiff.mp hy).2 (paired_mem.mpr ⟨(mem_sdiff.mp hy).1,by rw [this];exact (mem_sdiff.mp hz).1⟩)

theorem Sparse.charge_mem (f : Sparse A) (hx : x∈endpoints A c) :
    choice A c x*choice A c x∈restricted (single A c) := by
  unfold choice
  split
  · assumption
  exact (f.alternative hx).resolve_left (by assumption)

theorem Sparse.reserve (f : Sparse A) (c : G) :
    (endpoints A c).card≤2*(restricted (single A c)).card := by
  apply card_le_mul_card_image_of_maps_to (fun x hx => f.charge_mem hx)
  intro z _
  let W := (endpoints A c).filter fun x => choice A c x*choice A c x=z
  rcases W.eq_empty_or_nonempty with h|⟨x,hx⟩
  · change W.card≤2
    rw [h,card_empty]
    decide
  refine (card_le_card (t:={x,c/x}) ?_).trans card_le_two
  intro y hy
  obtain ⟨ha,hb⟩ := mem_filter.mp hx
  obtain ⟨hc,hd⟩ := mem_filter.mp hy
  rw [mem_insert,mem_singleton]
  exact f.small.charge_eq ha hc (hb.trans hd.symm)

theorem Critical.central (bnd : Critical A k) (hd : 3≤lost A) :
    ∃ c∈A*A, excess A c=2*lost A := by
  obtain ⟨c,hc,hm⟩ := bnd.find hd
  have hx := excess_le A c
  by_cases he : excess A c=2*lost A
  · exact ⟨c,hc,he⟩
  have he' : excess A c+2=2*lost A := by
    obtain ⟨r,hr⟩ := even_excess A c
    omega
  have hs := split_spread hc
  rw [show 2*lost A-excess A c=2 by omega] at hs
  obtain ⟨hsm,ht,hk⟩ := bnd.limit_case (by nlinarith [congrArg (·^2) he'])
  have hv := (show Sparse A from ⟨hsm,ht⟩).reserve c
  have hw := single_card A c
  rw [paired_card,(hk c hc).resolve_left (by omega)] at hw
  unfold excess at he'
  have hu := bnd.size
  have hh := loss_spec (single A c)
  rw [show (single A c).card=2 by omega,Nat.choose_self] at hh
  omega

end Pressure.Cover

end Directions
