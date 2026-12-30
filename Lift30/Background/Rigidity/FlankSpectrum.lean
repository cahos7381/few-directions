module

public import Lift30.Background.Rigidity.FlankForm

/-!
# Complete high-direction spectrum with up to two free vertices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Flank

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {M : ℕ}
theorem max_iff (ht : 3≤t) (hp : 0<N) (hg : IsPrimitiveRoot g N) :
    Has g N (t+2) (4*t-2) t ↔ 5*t-4≤N := by
  constructor
  · rintro ⟨S,hs,ha,hc,hm⟩
    obtain ⟨b,c,hb,hc',hN,rfl⟩ := two_form hp hg hs ha hc
    exact Layout.lower ht ((layout_iff ht hb hc' hN hg).mp hm)
  intro h
  exact ⟨_,layout_valid ht (show Layout N t (2*t-2) (3*t-2) by unfold Layout;omega) hg⟩

theorem ceiling_two (ht : 3≤t) : (t+2).choose 2=(t-2).choose 2+(4*t-2) := by
  have he (x : ℕ) : (x+1).choose 2=x+x.choose 2 := by
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
  rw [he,he,Run.loss (a:=t) (by omega)]
  omega

theorem host_bound (hp : 0<N) (h : Has g N n m t) : n≤N ∧ m≤N := by
  obtain ⟨S,hs,-,hc,hm⟩ := h
  exact ⟨hc ▸ (plain_fit hs).size hp,hm ▸ (plain_fit hs).count hp⟩

theorem two_iff (ht : 3≤t) (hp : 0<N) (hg : IsPrimitiveRoot g N) (hl : 2*t+1≤m) :
    Has g N (t+2) m t ↔ m≤N ∧ (m≤4*t-3 ∨ m=4*t-2 ∧ 5*t-4≤N) := by
  constructor
  · intro h
    obtain ⟨hn,hm⟩ := host_bound hp h
    have he := ceiling (by omega : 2≤t) (by omega) hg h
    rw [ceiling_two ht] at he
    refine ⟨hm,?_⟩
    rcases (show m≤4*t-2 by omega).eq_or_lt with rfl|h'
    · exact .inr ⟨rfl,(max_iff ht hp hg).mp h⟩
    exact .inl (by omega)
  rintro ⟨hN,h|⟨rfl,h⟩⟩
  · exact below ht hl h hN hg
  exact (max_iff ht hp hg).mpr h

theorem one_iff (ht : 2≤t) (hp : 0<N) (hg : IsPrimitiveRoot g N) (hl : 2*t-1≤m) :
    Has g N (t+1) m t ↔ m≤N ∧ m≤3*t-3 := by
  refine ⟨fun h => ?_,fun h => one_high ht hl h.2 h.1 hg⟩
  obtain ⟨hn,hm⟩ := host_bound hp h
  have he := ceiling ht (by omega) hg h
  have hu : (t+1).choose 2=t+t.choose 2 := by rw [Nat.choose_succ_succ,Nat.choose_one_right]
  rw [hu,Run.loss ht] at he
  omega

theorem zero_iff (ht : 3≤t) (hp : 0<N) (hg : IsPrimitiveRoot g N) (hl : 2*t-3≤m) :
    Has g N t m t ↔ m≤N ∧ m=2*t-3 := by
  constructor
  · intro h
    obtain ⟨hn,hm⟩ := host_bound hp h
    have he := ceiling (by omega : 2≤t) hn hg h
    rw [Run.loss (a:=t) (by omega)] at he
    omega
  rintro ⟨hN,rfl⟩
  have h : range t⊆range N := range_mono (by omega)
  obtain ⟨h₁,h₂,h₃⟩ := bounded hp hg h
  rw [card_range] at h₁
  rw [Run.interval (by omega),interval_size hg hN] at h₃
  exact ⟨_,h₂,Subset.refl _,h₁,h₃⟩

theorem first_band (hn : 5≤n) (ht : 2≤t) (hs : t≤n) (hp : 0<N)
    (hg : IsPrimitiveRoot g N) (hl : 2*n≤m+3) (hu : m+11≤4*n) :
    Has g N n m t ↔ m≤N ∧ m+(t-2).choose 2≤n.choose 2 := by
  constructor
  · intro h
    obtain ⟨h₁,h₂⟩ := host_bound hp h
    exact ⟨h₂,ceiling ht (by omega) hg h⟩
  rintro ⟨hN,h⟩
  rcases hs.eq_or_lt with rfl|hs
  · rw [Run.loss (a:=t) ht] at h
    exact (zero_iff (by omega) hp hg (by omega)).mpr ⟨hN,by omega⟩
  by_cases he : n=t+1
  · subst n
    have hv : (t+1).choose 2=t+t.choose 2 := by rw [Nat.choose_succ_succ,Nat.choose_one_right]
    rw [hv,Run.loss (a:=t) ht] at h
    exact one_high ht (by omega) (by omega) hN hg
  have hv := below (by omega : 3≤n-2) (by omega) (by omega) hN hg
  rw [show n-2+2=n by omega] at hv
  exact more_vertices (by omega) hv

theorem first_orders (hn : 5≤n) (hp : 0<N) (hl : 2*n≤m+3) (hu : m+11≤4*n) :
    Run.Order n m N ↔ m≤N := by
  constructor
  · rintro ⟨S,-,hc,hf⟩
    rw [←hc]
    exact hf.fits.count hp
  intro h
  have hg := Complex.isPrimitiveRoot_exp N hp.ne'
  have hv := below (by omega : 3≤n-2) (by omega) (by omega) h hg
  rw [show n-2+2=n by omega] at hv
  obtain ⟨S,-,-,hc,hm,he⟩ := host_exact hn (by omega) hp hg hv
  exact ⟨S,hc,hm,he⟩

end Turn.Flank

end Directions
