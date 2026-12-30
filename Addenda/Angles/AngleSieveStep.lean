module

public import Addenda.Angles.AngleSieveReduce

/-!
# The smallest positive spacing of a nonempty additive set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleSieve

open scoped Classical
open AngleGrid AngleRay
variable {ι : Type} {a i j k l : ι} {t : ℤ} {M N J K d u m n b : ℕ}
  {f g : ι → ℝ} {z v w : ι → ℤ}
variable {S B : Set ℕ} {h H T L : ℕ}

def shift (S : Set ℕ) (h : ℕ) := ∀ u∈S,u+h∈S

def closed (S : Set ℕ) := ∀ h∈S,shift S h

def spacing (S : Set ℕ) (d : ℕ) :=
  0<d ∧ (∃ u∈S,u+d∈S) ∧ ∀ N∈S,d∣N

theorem shift.times (hs : shift S h) (m : ℕ) : shift S (m*h) := by
  intro u hu
  induction m with
  | zero => simpa
  | succ m ih => rw [Nat.succ_mul,←add_assoc];exact hs _ ih

theorem closed.combo (hs : closed S) (hu : u∈S) (hv : N∈S) (m : ℕ) :
    u+m*N∈S := (hs _ hv).times m u hu

theorem least_distance (hs : closed S) (hu : u∈S) (hp : 0<u) :
    ∃ d, spacing S d := by
  have h : ∃ d,0<d ∧ ∃ v∈S,v+d∈S := ⟨u,hp,u,hu,hs _ hu _ hu⟩
  let d := Nat.find h
  obtain ⟨hd,v,hv,hw⟩ := Nat.find_spec h
  change 0<d at hd
  change v+d∈S at hw
  refine ⟨d,hd,⟨v,hv,hw⟩,fun N hn => Nat.dvd_of_mod_eq_zero ?_⟩
  by_contra he
  let q := N/d
  have hq : v+q*(v+d)+N%d=v+q*v+N := by
    rw [mul_add,←add_assoc,mul_comm q d]
    have := Nat.mod_add_div N d
    change N%d+d*q=N at this
    omega
  have hk : d≤N%d := Nat.find_min' h ⟨Nat.pos_of_ne_zero he,_,hs.combo hv hw q,
    by rw [hq];exact hs _ hn _ (hs.combo hv hv q)⟩
  exact (Nat.mod_lt _ hd).not_ge hk

theorem spacing.common (hd : spacing S d) (hs : shift S h) : d∣h := by
  obtain ⟨u,hu,_⟩ := hd.2.1
  exact (Nat.dvd_add_iff_right (hd.2.2 _ hu)).mpr (hd.2.2 _ (hs _ hu))

theorem spacing.greatest (hd : spacing S d) (ha : ∀ u∈S,h∣u) : h∣d := by
  obtain ⟨u,hu,hv⟩ := hd.2.1
  exact (Nat.dvd_add_iff_right (ha _ hu)).mpr (ha _ hv)

theorem spacing.hits (hd : spacing S d) (hs : closed S) (hh : 0<h)
    (hn : d∣N) : ∃ v∈S,v ≡ N [MOD h] := by
  obtain ⟨u,hu,hv⟩ := hd.2.1
  obtain ⟨k,rfl⟩ := hn
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  refine ⟨_,hs.combo (hs.combo hu hv k) hu ((k+1)*r),?_⟩
  show (u+k*(u+d)+(k+1)*r*u)%(r+1)=(d*k)%(r+1)
  rw [show u+k*(u+d)+(k+1)*r*u=d*k+(r+1)*((k+1)*u) by ring,
    Nat.add_mul_mod_self_left]

def least (S : Set ℕ) (h N : ℕ) := N∈S ∧ ∀ u∈S,u ≡ N [MOD h] → N≤u

theorem least.exists (hn : N∈S) (h : ℕ) : ∃ u,least S h u ∧ u ≡ N [MOD h] := by
  have ht : ∃ v∈S,v ≡ N [MOD h] := ⟨N,hn,Nat.ModEq.refl _⟩
  obtain ⟨hu,he⟩ := Nat.find_spec ht
  exact ⟨_,⟨hu,fun v hv hh => Nat.find_min' ht ⟨hv,hh.trans he⟩⟩,he⟩

end AngleSieve

end Directions
