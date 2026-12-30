module

public import Addenda.Counting.Critical28ArcBuild

/-!
# All integer rules lift to normalized witnesses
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


namespace Critical

variable {A B C U V E W : Finset ℂ} {q p j : ℕ}

variable {D : Finset ℂ} {g : ℕ}

variable {e i l : ℕ} {o f : Bool}

theorem build_run (hr : 0<r) (hs : 2*e≤h) (hd : h∣n)
    (hf : n=0 ∨ (2*r+1)*h<n) (hc : o=true → 0<n) (b : Built V h false e p) :
    ∃ T, Built T n o (r*h+e) p ∧ mirror T=false := by
  have hh : 0<h := by have := b.pos;omega
  obtain ⟨v,hv,ht,hw,hg⟩ := choose_step hh hr hd hf
  let S := arc v (2*r+1)
  let T := join h S V
  have fr : Frame h r e p false S V :=
    ⟨hr,hs,arc_unit_set hv _,mem_arc.mpr ⟨0,by omega,pow_zero _⟩,
      ht.card (unit_ne hv) (by omega),b⟩
  have ha : ArcTest S 1 := arc_site hr hv ht
  have s := fr.node (.inr ha)
  have hm : ArcTest (proj h T) 1 := by rw [show proj h T=S from fr.outer_eq];exact ha
  have hv' : 2*(r*h+e)=T.card+1 := fr.volume
  have ho : Odd T.card := ⟨r*h+e-1,by omega⟩
  refine ⟨T,built fr.unit fr.symmetry hv' ?_ b.positive fr.one ?_ ?_,s.mirror_run fr.unit hm⟩
  · have hu : ¬proj h T=layer (proj h T).card 1 :=
      fun he => layer_not_rigid (by have : 3≤(proj h T).card := s.wide;omega) one_ne_zero he
        (hm.rigid (power_unit fr.unit _) s.odd)
    rw [s.exact_count fr.unit fr.symmetry ho,fr.inner_eq,b.count,factor,ite_eq_right hu,mul_one]
  · apply fr.powered hd
    intro z hz
    obtain ⟨j,-,rfl⟩ := mem_arc.mp hz
    rw [←pow_mul,mul_comm,pow_mul,hw,one_pow]
  intro hfo
  have hn := hc hfo
  obtain ⟨a,ha,he⟩ := hg hn
  have hp := Nat.mul_pos (by omega : 0<2*r+1) hh
  refine ⟨by omega,_,ha,?_⟩
  intro hx
  have hu : a^h∈S := fr.outer_eq.subset (in_proj.mpr ⟨_,hx,rfl⟩)
  rw [he] at hu
  exact leading_gap (k:=2*r+1) ht (unit_ne hv) hu

theorem Table.make (s : Table n o k p f) (hn : n≠1) (hc : o=true → 0<n) :
    ∃ T, Built T n o k p ∧ mirror T=f := by
  induction s with
  | single clear =>
    obtain ⟨T,hT⟩ := first_blank hn clear
    refine ⟨T,hT,mirror_hole ?_ (by decide : 0<1)⟩
    apply (narrow_test hT.unit hT.width).mp
    by_contra hf
    have := wide_rank hT.unit hT.width hf
    omega
  | puncture big fit clear =>
    have b := build_puncture big fit clear
    refine ⟨_,b,mirror_hole (to_hole (by omega) b.width.symm b.unit ?_) (by omega)⟩
    intro x hx
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_div.mp hx
    exact div_root (by omega) (mem_erase.mp hu).2 (mem_erase.mp hv).2
  | long big fit =>
    obtain ⟨T,b,hT⟩ := build_long big fit hc
    exact ⟨_,b,mirror_long hT b.unit b.width⟩
  | run steps side group fit inner ih =>
    have hp := inner.rank
    obtain ⟨V,b,-⟩ := ih (by omega) (by omega)
    exact build_run steps side group fit hc b
  | whole steps side group clear inner ih =>
    have hp := inner.rank
    obtain ⟨V,b,hb⟩ := ih (by omega) (by omega)
    obtain ⟨T,w,hw⟩ := build_whole steps side group clear b
    exact ⟨_,w,hw.trans hb⟩

/-- Exact integer characterization. For order zero use the closed flag.
At positive order, the open flag asks that differences between the missing
positions generate the ambient cyclic group. -/
theorem attainable (hn : n≠1) (hc : o=true → 0<n) :
    Table n o k p f ↔ ∃ T, Entry T n o k p ∧ mirror T=f := by
  refine ⟨fun s => ?_,?_⟩
  · obtain ⟨T,hT,hf⟩ := s.make hn hc
    exact ⟨_,hT.toEntry,hf⟩
  rintro ⟨T,hT,rfl⟩
  exact hT.table


end Critical

end Bands
end Directions
