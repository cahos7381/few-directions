/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Repeated.ObserverSupport

/-!
# Positive class frequencies supply early and late observers
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild.Flow

open MeasureTheory Topology Function Average

variable {Ω : Type*} {P : Flow Ω} {ω : Ω} {d i j k : ℤ}
  {v : ℤ → ℝ} {u r : ℝ} {a M : ℕ}

def ManyPeers (v : ℤ → ℝ) (u : ℝ) (a : ℕ) :=
  ∀ M : ℕ, 0 < M → 2*M+1 < #{j ∈ range (a*M) | v (j:ℕ) = u}

theorem peers_enough (hp : 0 < r) (hf : Tendsto (front v u) atTop (𝓝 r)) :
    ∃ a, 0 < a ∧ ManyPeers v u a := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (hf.eventually (lt_mem_nhds (show r/2 < r by linarith)))
  obtain ⟨K,hK⟩ := exists_nat_gt (3/(r/2))
  let a := N+K+1
  have ha : 0 < a := by unfold a; omega
  refine ⟨a,ha,?_⟩
  intro M hM
  have h₁ : N ≤ a*M := (show N ≤ a by unfold a; omega).trans
    (Nat.le_mul_of_pos_right a hM)
  have h₂ : (3:ℝ) < r/2*a := by
    have hka : (K:ℝ) ≤ a := by exact_mod_cast (show K ≤ a by unfold a; omega)
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < r/2)).mp (hK.trans_le hka)
  have h₃ := hN (a*M) h₁
  change r/2 < (#{j ∈ range (a*M) | v (j:ℕ) = u} : ℝ) / (a*M : ℕ) at h₃
  rw [lt_div_iff₀ (by positivity : 0 < ((a*M:ℕ):ℝ)),Nat.cast_mul,←mul_assoc] at h₃
  have h₄ : (3:ℝ)*M < (#{j ∈ range (a*M) | v (j:ℕ) = u} : ℝ) :=
    (mul_lt_mul_of_pos_right h₂ (by positivity : 0 < (M:ℝ))).trans h₃
  have h₅ : 3*M < #{j ∈ range (a*M) | v (j:ℕ) = u} := by exact_mod_cast h₄
  omega

theorem Atomic.many (ha : P.Atomic ω) (i : ℤ) :
    ∃ a, 0 < a ∧ ManyPeers (P.speed ω) (P.speed ω i) a := by
  obtain ⟨f,_,_,hp,hf⟩ := ha
  exact peers_enough (hp i) (hf _).right

theorem Atomic.outside (ha : P.Atomic ω) (i : ℤ) (H : Finset ℤ) :
    ∃ k, k ∉ H ∧ P.speed ω k = P.speed ω i := by
  obtain ⟨a,_,hm⟩ := ha.many i
  by_contra! hn
  have hle : #{j ∈ range (a*(H.card+1)) | P.speed ω (j:ℕ) = P.speed ω i} ≤ H.card := by
    apply card_le_card_of_injOn (fun n : ℕ => (n:ℤ))
    · intro j hj
      exact by_contra fun h => hn j h (mem_filter.mp hj).2
    intro j _ k _ he
    exact Int.ofNat_inj.mp he
  have := hm (H.card+1) (by omega)
  omega

theorem peers_far (hm : ManyPeers v u a) (hM : 0 < M) (f : ℕ → ℤ)
    (hi : ∀ j k : ℕ, v j = u → v k = u → f j = f k → j = k) :
    ∃ j : ℕ, j < a*M ∧ v j = u ∧ M < (f j).natAbs := by
  by_contra! hn
  have hle : #{j ∈ range (a*M) | v (j:ℕ) = u} ≤ (Tail.axis M).card := by
    apply card_le_card_of_injOn f
    · intro j hj
      have := hn j (mem_range.mp (mem_filter.mp hj).1) (mem_filter.mp hj).2
      exact mem_Icc.mpr (by omega)
    intro j hj k hk he
    exact hi j k (mem_filter.mp hj).2 (mem_filter.mp hk).2 he
  rw [Tail.size_axis] at hle
  exact (hm M hM).not_ge hle

theorem contact_inj (hd : P.Travelling ω) (hs : P.Single ω) (he : P.Separated ω)
    (hp : P.HasRayPlots ω) (hy : P.speed ω 0 < P.speed ω d)
    (hi : P.speed ω i = P.speed ω 0) (hj : P.speed ω j = P.speed ω 0)
    (hc : P.contact ω i d = P.contact ω j d) : i = j := by
  obtain ⟨Q,D,G,hp⟩ := hp 0 (i.natAbs+j.natAbs+d.natAbs)
  rw [hs.agree i d,hs.agree j d] at hc
  exact hp.injective_contact he hd (mem_Icc.mpr (by omega)) (mem_Icc.mpr (by omega))
    (mem_Icc.mpr (by omega)) (by rw [hi];exact hy.ne') (hi.trans hj.symm) hc

theorem Atomic.room (ha : P.Atomic ω) (hd : P.Travelling ω) (hs : P.Single ω)
    (he : P.Separated ω) (hp : P.HasRayPlots ω) (hy : P.speed ω 0 < P.speed ω d)
    (hc : P.Swap ω 0 0 d) : ∃ a, P.Room ω a 0 0 d := by
  obtain ⟨f,_,_,hpos,hfreq⟩ := ha
  obtain ⟨a,_,ha⟩ := peers_enough (hpos 0) (hfreq _).right
  obtain ⟨b,_,hb⟩ := peers_enough (v:=fun i => P.speed ω (-i)) (hpos 0) (hfreq _).left
  refine ⟨a+b,?_⟩
  intro M hM
  have hzero := hs.contact_of hc
  obtain ⟨i,hi,hvi,hci⟩ := peers_far ha hM (fun j => P.contact ω j d)
    (fun j k hj hk hh => Int.ofNat_inj.mp (contact_inj hd hs he hp hy hj hk hh))
  obtain ⟨j,hj,hvj,hcj⟩ := peers_far hb hM (fun j => P.contact ω (-j) d)
    (fun j k hj hk hh => Int.ofNat_inj.mp (neg_injective (contact_inj hd hs he hp hy hj hk hh)))
  have h₁ := hd.contacts_mono hs he hvi.symm (Int.natCast_nonneg i) hy
  have hy' : P.speed ω (-j) < P.speed ω d := hvj ▸ hy
  have h₂ := hd.contacts_mono hs he hvj (neg_nonpos.mpr (Int.natCast_nonneg j)) hy'
  rw [add_mul] at *
  refine ⟨-(j:ℤ),P.contact ω (-j) d,i,P.contact ω i d,hvj.symm,hd.contacts hy'.ne,
    by omega,?_,hvi.symm,hd.contacts (by rw [hvi];exact hy.ne),by omega,?_⟩
  all_goals simp only [P.initial,sub_zero,Int.natAbs_neg,Int.natAbs_natCast];omega

end Directions.BandGap.Lift.Rank.Wild.Flow
