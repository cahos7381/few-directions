module

public import Addenda.Counting.Critical28AssembleFrame

/-!
# Realizing exactly the factors contributed by a full quotient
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

theorem Frame.whole (s : Frame h r e p true (roots (2*r+1)) V) :
    Whole (join h (roots (2*r+1)) V) h 1 := by
  have hh := s.pos
  have hp := s.inner.nonempty
  obtain ⟨v,hv⟩ := hp
  have hx : (1:ℂ)∈proj h V := in_proj.mpr ⟨_,hv,s.inner.normed _ hv⟩
  constructor
  · rw [s.outer_eq,s.card,layer]
    simp
  · rw [s.missing,missingOrbit,card_sdiff_of_subset _,card_lift hh,
      card_singleton,one_mul]
    · have := s.inner.room.clear s.inner.unit s.inner.nonempty
      omega
    · exact fun _ hu => mem_singleton.mp hu ▸ norm_one
    · intro u hu
      rw [mem_lift hh,mem_singleton]
      exact s.inner.normed _ hu
  intro i hi hi' hd
  rw [s.missing] at hd
  exact (mem_range.mp hi).not_ge ((s.inner.room.2 rfl).2 _ hx _ hi' hd)

theorem build_whole (hr : 0<r) (hs : 2*e<h) (hd : (2*r+1)*h∣n)
    (hc : o=true → (2*r+1)*h<n) (b : Built V h true e p) :
    ∃ T, Built T n o (r*h+e) (p*2^r) ∧ mirror T=mirror V := by
  let S := roots (2*r+1)
  let T := join h S V
  have hp : 0<2*r+1 := by omega
  have hh : 0<h := by omega
  have hf : Frame h r e p true S V :=
    ⟨hr,hs.le,fun _ hx => roots_unit hp hx,one_mem_roots hp,card_roots hp,b⟩
  have w : Whole T h 1 := hf.whole
  have s := hf.node (.inl w)
  have ht := hf.unit
  have hw : 2*(r*h+e)=T.card+1 := hf.volume
  have ha : Odd T.card := ⟨r*h+e-1,by omega⟩
  have hn (x : ℂ) (hx : x∈T) : x^((2*r+1)*h)=1 := by
    have he : x^h∈S := hf.outer_eq.subset (in_proj.mpr ⟨_,hx,rfl⟩)
    rw [mul_comm _ h,pow_mul]
    exact (mem_roots hp).mp he
  refine ⟨T,built ht hf.symmetry hw ?_ (Nat.mul_pos b.positive (by positivity)) hf.one ?_ ?_,?_⟩
  · rw [s.exact_count ht hf.symmetry ha,hf.inner_eq,b.count,factor,ite_eq_left w.eqn,half,
      hf.outer_eq,hf.card,show (2*r+1+1)/2-1=r by omega]
  · intro x hx
    obtain ⟨j,rfl⟩ := hd
    rw [pow_mul,hn _ hx,one_pow]
  · intro hc'
    have he := hc hc'
    have hm := Nat.mul_pos hp hh
    have hg := Apex.edge_root (show 0<n by omega)
    exact ⟨by omega,_,hg,fun hx => hg.pow_ne_one_of_pos_of_lt (by omega) he (hn _ hx)⟩
  exact (s.mirror_full ht w).trans (congrArg mirror hf.inner_eq)


end Critical

end Bands
end Directions
