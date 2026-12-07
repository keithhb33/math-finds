import Guess

namespace IMark

/-- Three bits hold every game value, as well as the unavailable-move marker. -/
def abv (q p c : Nat) : BitVec 3 := BitVec.ofNat 3 (G (p*q+c))

/-- The finite version of the game's least excluded value. -/
def bmex (a b c d : BitVec 3) : BitVec 3 :=
  let missing (v : BitVec 3) := a != v && b != v && c != v && d != v
  if missing 0 then 0 else if missing 1 then 1 else if missing 2 then 2
  else if missing 3 then 3 else 4

theorem mex_lt_eight (a b c d : Nat) : mex4 a b c d < 8 := by
  simp only [mex4]
  repeat' split
  all_goals decide

theorem G_lt_eight (n : Nat) : G n < 8 := by
  rw [G]
  split
  · decide
  · apply mex_lt_eight

private theorem bmex_congruent (a b c d : BitVec 3) :
    BitVec.ofNat 3 (mex4 a.toNat b.toNat c.toNat d.toNat) = bmex a b c d := by
  decide +revert

theorem cast_mex (a b c d : Nat) (ha : a < 8) (hb : b < 8)
    (hc : c < 8) (hd : d < 8) :
    BitVec.ofNat 3 (mex4 a b c d) = bmex (BitVec.ofNat 3 a)
        (BitVec.ofNat 3 b) (BitVec.ofNat 3 c) (BitVec.ofNat 3 d) := by
  have h := bmex_congruent (BitVec.ofNat 3 a) (BitVec.ofNat 3 b)
    (BitVec.ofNat 3 c) (BitVec.ofNat 3 d)
  simpa only [BitVec.toNat_ofNat, show 2^3 = 8 by decide, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hd] using h

theorem affine_mod (q p c d : Nat) (h : p % d = 0) :
    (p*q+c)%d = c%d := by
  calc
    _ = ((p/d*d)*q+c)%d := by rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)]
    _ = (d*((p/d)*q)+c)%d := by rw [Nat.mul_comm (p/d) d, Nat.mul_assoc]
    _ = _ := Nat.mul_add_mod d _ _

theorem affine_div (q p c d : Nat) (h : p % d = 0) (hd : 0 < d) :
    (p*q+c)/d = (p/d)*q+c/d := by
  calc
    _ = ((p/d*d)*q+c)/d := by rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)]
    _ = (d*((p/d)*q)+c)/d := by rw [Nat.mul_comm (p/d) d, Nat.mul_assoc]
    _ = _ := Nat.mul_add_div hd _ _

/-- Domain disjunctions are phrased in bitvectors so that `bv_decide` can use them. -/
def allowedBits (r : Nat) (v : BitVec 3) : Prop :=
  if r%6=1 ∨ r%6=5 then v=0
  else if r%6=2 then v=1 ∨ v=2
  else if r%6=4 then v=1 ∨ v=2 ∨ v=3
  else if r%6=0 then v=1 ∨ v=2 ∨ v=3 ∨ v=4
  else if r%18=9 then v=0 ∨ v=1 ∨ v=2 ∨ v=3
  else v=1 ∨ v=2 ∨ v=3

instance (r : Nat) (v : BitVec 3) : Decidable (allowedBits r v) := by
  unfold allowedBits; infer_instance

theorem affine_domain (q p c : Nat) (hc : 18 ≤ c) (hp : p%18=0) :
    allowedBits c (abv q p c) := by
  have h := bounds (p*q+c) (by omega)
  unfold allowed at h
  have r6 := affine_mod q p c 6 (by omega)
  have r18 := affine_mod q p c 18 hp
  rw [r6,r18] at h
  unfold allowedBits abv
  generalize G (p*q+c) = v at *
  split at h <;> simp_all
  all_goals repeat' split at h <;> simp_all
  all_goals have cases : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 := by omega
  all_goals rcases cases with h|h|h|h|h <;> subst v <;> first | decide | omega

theorem affine_rec (q p c : Nat) (hc : 3 ≤ c) (h2 : p%2=0) (h3 : p%3=0) :
    abv q p c = bmex (abv q p (c-1)) (abv q p (c-3))
      (if c%2=0 then abv q (p/2) (c/2) else 5)
      (if c%3=0 then abv q (p/3) (c/3) else 5) := by
  unfold abv
  rw [recurrence (p*q+c) (by omega)]
  rw [show p*q+c-1 = p*q+(c-1) by omega, show p*q+c-3 = p*q+(c-3) by omega,
    affine_mod q p c 2 h2, affine_mod q p c 3 h3, affine_div q p c 2 h2 (by decide),
    affine_div q p c 3 h3 (by decide)]
  split <;> split <;> apply cast_mex <;> first | apply G_lt_eight | decide

def gbv (k a b j : Nat) : BitVec 3 := BitVec.ofNat 3 (guess k a b j)

theorem guess_lt_eight (k a b j : Nat) (ha : a < 8) (hb : b < 8) :
    guess k a b j < 8 := by
  by_cases h : 3 ≤ j
  · rw [guess_rec k a b j h]; apply mex_lt_eight
  · have cases : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases cases with h|h|h <;> subst j <;> simp [guess_zero, guess_one, guess_two, ha, hb]

/-- A guessed row shares both exact division followers with the actual game.
Its subtraction followers are entries of the same guessed row. -/
theorem guess_bv_rec (q p c k a b j : Nat) (hs : 6*k = p*q+c)
    (ha : a < 8) (hb : b < 8) (hj : 3 ≤ j) (hp2 : p%2=0) (hp3 : p%3=0) :
    gbv k a b j = bmex (gbv k a b (j-1)) (gbv k a b (j-3))
      (if (c+j)%2=0 then abv q (p/2) ((c+j)/2) else 5)
      (if (c+j)%3=0 then abv q (p/3) ((c+j)/3) else 5) := by
  unfold gbv abv
  rw [guess_rec k a b j hj, hs, Nat.add_assoc, affine_mod q p (c+j) 2 hp2,
    affine_mod q p (c+j) 3 hp3, affine_div q p (c+j) 2 hp2 (by decide),
    affine_div q p (c+j) 3 hp3 (by decide)]
  split <;> split <;> apply cast_mex <;> first
    | exact guess_lt_eight _ _ _ _ ha hb
    | apply G_lt_eight
    | decide

/-- For a slope that does not fix divisibility, keep the operand itself.
In both branches it is the true game value at an available division. -/
def affineDivGuess (q p c d : Nat) : BitVec 3 :=
  if p%d=0 then
    if c%d=0 then abv q (p/d) (c/d) else 5
  else if (p*q+c)%d=0 then BitVec.ofNat 3 (G ((p*q+c)/d)) else 5

theorem affineDivGuess_correct (q p c d : Nat) (hd : 0 < d) :
    affineDivGuess q p c d = BitVec.ofNat 3
      (if (p*q+c)%d=0 then G ((p*q+c)/d) else 5) := by
  unfold affineDivGuess
  split
  · rename_i h
    rw [affine_mod q p c d h, affine_div q p c d h hd]
    split <;> rfl
  · split <;> rfl

theorem affine_rec_loose (q p c : Nat) (hc : 3 ≤ c) :
    abv q p c = bmex (abv q p (c-1)) (abv q p (c-3))
      (affineDivGuess q p c 2) (affineDivGuess q p c 3) := by
  unfold abv
  rw [affineDivGuess_correct q p c 2 (by decide), affineDivGuess_correct q p c 3 (by decide),
    recurrence (p*q+c) (by omega), show p*q+c-1 = p*q+(c-1) by omega,
    show p*q+c-3 = p*q+(c-3) by omega]
  apply cast_mex
  · apply G_lt_eight
  · apply G_lt_eight
  all_goals split <;> first | apply G_lt_eight | decide

/-- All possible residues of an affine position are covered by the 18
residues of its parameter. This also permits coarser classes of starts. -/
theorem affine_domain_union (q p c : Nat) (hc : 18 ≤ c) (P : BitVec 3 → Prop)
    (cover : ∀ t : Fin 18, ∀ v : BitVec 3, allowedBits (p*t.val+c) v → P v) :
    P (abv q p c) := by
  have h := affine_domain 0 0 (p*q+c) (by omega) (by decide)
  have h18 : (p*q+c)%18 = (p*(q%18)+c)%18 := by
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  have h6 : (p*q+c)%6 = (p*(q%18)+c)%6 := by omega
  apply cover ⟨q%18,Nat.mod_lt _ (by decide)⟩
  unfold allowedBits at *
  simp only [h6, h18] at h
  simpa only [abv, Nat.zero_mul, Nat.zero_add] using h

end IMark
