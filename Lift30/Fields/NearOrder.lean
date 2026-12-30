/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.NearRound
/-!
# Large admissible periods and the one-point deficit
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {p c b : ℂ} {k j l : ℕ}

/-- Maximality among multiples suffices for torsion rigidity. -/
structure MaxOrder (K : IntermediateField ℚ ℝ) (r : ℕ) : Prop where
  admissible : Admissible K r
  upper : ∀ j, r∣j → Admissible K j → j≤r

theorem OrderBound.maximal (h : OrderBound K t) (ha : Admissible K r)
    (ht : t<2*r) : MaxOrder K r := by
  refine ⟨ha,?_⟩
  intro j hd hu
  have hj := h _ hu
  obtain ⟨k,hk⟩ := hd
  by_cases hk' : k≤1
  · rw [hk];simpa using Nat.mul_le_mul_left r hk'
  have hl := Nat.mul_le_mul_left r (show 2≤k by omega)
  omega

theorem MaxOrder.torsion (h : MaxOrder K t) (hu : u^2∈K) (hw : IsPrimitiveRoot w t)
    (ha : Axes K u w) (hx : Axes K u x) (hm : 0<m) (he : x^m=1) : x^t=1 := by
  have ht : 0<t := by have := h.admissible.1;omega
  have hb : 0<orderOf x :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,he⟩)
  have hc : 0<t.lcm (orderOf x) := Nat.lcm_pos ht hb
  have hroot := hw.pow_mul_pow_lcm (IsPrimitiveRoot.orderOf x) ht.ne' hb.ne'
  have hl := Nat.le_of_dvd hc (Nat.dvd_lcm_left ..)
  have ht' : 4≤t.lcm (orderOf x) := by have := h.admissible.1;omega
  have hupper (v : ℂ) (hv : IsPrimitiveRoot v (t.lcm (orderOf x))) (hz : Axes K u v) :
      t.lcm (orderOf x) ≤ t := by
    refine h.upper _ (Nat.dvd_lcm_left ..) ⟨ht',v,hv,2*v.re,K.mul_mem (by norm_num) hz.1,?_⟩
    rw [Complex.inv_eq_conj (roots_unit hc ((mem_roots hc).mpr hv.pow_eq_one)),Complex.add_conj]
  have heq := le_antisymm
    (hupper _ hroot (Axes.mul hu (Axes.pow hu ha _) (Axes.pow hu hx _))) hl
  exact orderOf_dvd_iff_pow_eq_one.mp (heq ▸ Nat.dvd_lcm_right t (orderOf x))

theorem MaxOrder.even (h : MaxOrder K t) : Even t := by
  rcases Nat.even_or_odd t with he|ho
  · exact he
  have ht : 0<t := by have := h.admissible.1;omega
  obtain ⟨u,_,hu,hall⟩ := h.admissible.axes
  obtain ⟨_,w,hw,_⟩ := h.admissible
  have h₁ : Axes K u (-1) := ⟨by simp,0,K.zero_mem,by simp⟩
  have h₂ := h.torsion hu hw (hall _ ((mem_roots ht).mpr hw.pow_eq_one)) h₁
    (by decide : 0<2) (by norm_num)
  rw [ho.neg_one_pow] at h₂
  norm_num at h₂


theorem Five.complete (h : Five) :
    ∃ N, ∀ P : Finset ℂ, General P → N≤P.card →
      ∀ (K : IntermediateField ℚ ℝ) t, Over K P → OrderBound K t → Near P t →
      ∃ Q q r F, OrbitFill P Q K q r F := by
  obtain ⟨N,hN⟩ := h.round_above
  refine ⟨max N 6,?_⟩
  intro P hg hn K t hp hb hu
  obtain ⟨F,hF⟩ := hN P hg (by omega) K t hp hb hu
  obtain ⟨Q,q,r,hh⟩ := hu.complete hp hb (by omega) hg hF
  exact ⟨Q,q,r,F,hh⟩

theorem OrbitFill.large (h : OrbitFill P Q K q r F) (hn : Near P t) : 5≤r := by
  have hc := card_le_card h.hull.sub
  have he := h.saving
  have hg := hn.saving
  by_contra! h'
  have ho := (hn.four (by omega)).2
  rw [Nat.odd_iff] at ho
  have := h.size
  rw [show r=4 by omega] at this
  omega

theorem OrbitFill.maximal (h : OrbitFill P Q K q r F) (hb : OrderBound K t)
    (hm : 2*(lines P).card+t<4*P.card) : MaxOrder K r :=
  hb.maximal h.admissible (by have := card_le_card h.hull.sub;have := h.saving;omega)

theorem OrbitFill.paired (h : OrbitFill P Q K q r F) (he : Even r) : ∃ c, Paired Q c := by
  have hr : 0<r := by have := h.admissible.1;omega
  have hp : Paired (Q.image F) 0 := by
    intro x hx
    rw [zero_sub]
    exact ⟨by simpa using h.periodic (-1) ((mem_roots hr).mpr he.neg_one_pow) _ hx,
      fun hc => unit_ne (h.unit _ hx) (neg_eq_self.mp hc)⟩
  have hh := hp.image F.symm
  rw [image_affine_symm] at hh
  exact ⟨_,hh⟩

theorem OrbitFill.peak (h : OrbitFill P Q K q t F) (hb : OrderBound K t) :
    Peak Q K q t F :=
  ⟨h.size,by rw [←h.hull.same];exact h.saving,⟨h.admissible,hb⟩,h.unit,h.exact,h.periodic⟩

/-- Parity excludes all lower periods at a one-point deficit. -/
theorem OrbitFill.one (h : OrbitFill P Q K q r F) (hb : OrderBound K t)
    (he : Even t) (hn : P.card+1=k*t) (hm : (lines P).card+t≤2*(k*t)) :
    r=t ∧ q=k ∧ Q.card=P.card+1 := by
  have ht := hb.six
  have hc := card_le_card h.hull.sub
  have hs := h.saving
  have hu := hb _ h.admissible
  have hv := h.size
  have hr := (hb.maximal h.admissible (by omega)).even
  have h₁ : Even Q.card := hv.symm ▸ hr.mul_left q
  have h₂ : Even (P.card+1) := hn.symm ▸ he.mul_left k
  rw [Nat.even_iff] at h₁ h₂
  have hrt : r=t := by omega
  subst r
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right (by omega : 0<t) (by omega),by omega⟩

theorem Five.one (h : Five) :
    ∃ N, ∀ P : Finset ℂ, General P → N≤P.card →
      ∀ (K : IntermediateField ℚ ℝ) t q, Over K P → OrderBound K t → Even t →
        P.card+1=q*t → (lines P).card+t≤2*(q*t) →
          ∃ z F, Repairs P z ∧ Hull P (insert z P) ∧ Peak (insert z P) K q t F := by
  obtain ⟨N,hN⟩ := h.complete
  refine ⟨max N (10^6),?_⟩
  intro P hg hn K t q hp hb he hq hm
  obtain ⟨Q,j,r,F,hf⟩ := hN P hg (by omega) K t hp hb
    (Near.one (by omega) hb.six he hq hm)
  obtain ⟨rfl,rfl,hc⟩ := hf.one hb he hq hm
  have hs := hf.hull.sub
  have hd : (Q \ P).card=1 := by rw [card_sdiff_of_subset hs,hc];omega
  obtain ⟨z,hz⟩ := card_eq_one.mp hd
  have hu := sdiff_union_of_subset hs
  rw [hz,singleton_union] at hu
  have hz' := mem_sdiff.mp (show z∈Q \ P by rw [hz];simp)
  exact ⟨z,F,⟨hz'.2,by rw [hu];exact hf.paired he⟩,by rw [hu];exact hf.hull,
    by rw [hu];exact hf.peak hb⟩

end Directions.BandGap.Lift.Drop

