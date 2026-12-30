module

public import Addenda.Counting.Critical28Mirror

/-!
# Every positive count has a finite certificate in the integer table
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

variable {e i l : ℕ} {o : Bool}

theorem LongTest.room (s : LongTest T k) (ht : UnitSet T) (ho : InOrbit T n) :
    n=0 ∨ 2*k<n := by
  obtain ⟨_,_,v,hv,hd,-⟩ := s
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_div.mp hv
  by_cases hn : n=0
  · exact Or.inl hn
  right
  apply lt_of_not_ge
  intro hl
  apply hd n (by omega) (by omega)
  rw [div_pow,ho _ hx _ hy,div_self (pow_ne_zero _ (unit_ne (ht _ hy)))]

theorem Entry.table (s : Entry T n o k p) : Table n o k p (mirror T) := by
  induction k using Nat.strong_induction_on generalizing T n o p with
  | ind k ih =>
    have hk := s.pos
    have ht := s.unit
    have hr := s.rigid
    have hw := s.width
    have hp := s.positive
    have ho := s.room
    have ha : Odd T.card := ⟨k-1,by omega⟩
    have he := s.count
    by_cases hn : Punctured T k
    · rw [mirror_hole hn hk]
      rw [hn.card hk] at he
      by_cases he' : k=1
      · subst k
        rw [word_one] at he
        rw [←he]
        apply Table.single
        intro hf
        subst o
        have := ho.clear ht s.nonempty
        omega
      rw [←he,←primitive_eq hk]
      apply Table.puncture (by omega)
      · by_cases hu : n=0
        · rw [hu];exact dvd_zero _
        exact punctured_order hn (by omega) (by omega) ho.1
      intro hf
      subst o
      have := ho.clear ht s.nonempty
      omega
    have hk' := wide_rank ht hw (mt (narrow_test ht hw).mp hn)
    by_cases hl : LongTest T k
    · rw [mirror_long hl ht hw]
      rw [hl.count ht hr hw hk'] at he
      rw [←he]
      exact Table.long hk' (hl.room ht ho.1)
    have hx : 0<(catalogue T).card := by omega
    obtain ⟨X,hX⟩ := card_pos.mp hx
    have f := (in_catalogue ht ha).mp hX
    have hx' : X.card=k := by have := f.width;omega
    obtain ⟨h,z,w⟩ := detect f hr (by omega) (by rwa [hx']) (by rwa [hx'])
    obtain ⟨r,hr'⟩ := w.odd
    have hrp : 0<r := by have := w.wide;omega
    let e := half (slice h T z)
    have hev : 2*e=(slice h T z).card+1 := by
      unfold e half
      obtain ⟨_,hf⟩ := w.odd_slice
      omega
    have hs : 2*e≤h := by have := w.partial_size;omega
    have hq : k=r*h+e := by
      have hc := w.count ht
      rw [hr',Nat.add_sub_cancel,mul_assoc] at hc
      omega
    have he' : e<k := by have := Nat.mul_pos hrp w.pos;omega
    rw [w.exact_count ht hr ha] at he
    have hp' : 0<(catalogue (slice h T z)).card := by
      by_contra! hv
      rw [Nat.eq_zero_of_le_zero hv,zero_mul] at he
      omega
    have step (c : Bool) (hn' : Room (slice h T z) h c) :
        Table h c e (catalogue (slice h T z)).card (mirror (slice h T z)) :=
      ih e he' (T:=slice h T z) ⟨slice_unit ht _ _,w.rigid ht hr,hev,hn',rfl,hp'⟩
    rw [←he,hq]
    rcases w.kind with d|d
    · have hc := w.inner_room d
      have hl := hc.clear (slice_unit ht _ _) w.nonempty
      have hf : factor T h z=2^r := by
        rw [factor,ite_eq_left d.eqn,half,hr',show (2*r+1+1)/2-1=r by omega]
      rw [hf,w.mirror_full ht d]
      apply Table.whole hrp (by omega) (by rw [←hr']; exact w.period_full ht ho.1 d) _
        (step true hc)
      intro hf
      subst o
      rw [←hr']
      exact w.outside ht ho d
    have hc := d.rigid (power_unit ht _) w.odd
    have hg := w.period_arc ht ho.1 d
    have hf : factor T h z=1 := by
      rw [factor,ite_eq_right]
      intro hfalse
      exact layer_not_rigid (by have := w.wide;omega) (unit_ne (w.norm ht)) hfalse hc
    rw [hf,mul_one,w.mirror_run ht d]
    rw [hr'] at hg
    exact Table.run hrp hs (w.period ht ho.1) hg
      (step false ⟨slice_orbit _ _ _,by simp⟩)


end Critical

end Bands
end Directions
