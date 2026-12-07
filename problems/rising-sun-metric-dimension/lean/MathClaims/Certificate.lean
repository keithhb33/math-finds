import MathClaims.RisingSun

/-!
# Certificates for shortest paths and two-landmark resolving sets

An integer-valued candidate is a shortest-path distance if it vanishes exactly
at its landmark, decreases by at most one across each edge, and admits an
edge decreasing it by exactly one at every other vertex.
-/

namespace MathClaims.RisingSun

/-- A local certificate proves shortest-path distances for every vertex. -/
theorem distance_of_potential {n : Nat} (w : Vertex n) (f : Vertex n → Nat)
    (zero : ∀ u, f u = 0 ↔ u = w)
    (lip : ∀ u v, edge n u v = true → f u ≤ f v + 1)
    (down : ∀ u, u ≠ w → ∃ v, edge n u v = true ∧ f v + 1 = f u)
    (u : Vertex n) : IsDistance n u w (f u) := by
  have reaches (k : Nat) : ∀ x, f x = k → Walk n k x w := by
    induction k with
    | zero => exact fun x hx => (zero x).1 hx
    | succ k ih =>
      intro x hx
      have hxw : x ≠ w := by
        intro heq
        have := (zero x).2 heq
        omega
      obtain ⟨y, hxy, hy⟩ := down x hxw
      exact ⟨y, hxy, ih y (by omega)⟩
  have bound (k : Nat) : ∀ x, Walk n k x w → f x ≤ k := by
    induction k with
    | zero => exact fun x hx => Nat.le_of_eq ((zero x).2 hx)
    | succ k ih =>
      intro x h
      obtain ⟨y, hxy, hy⟩ := h
      exact Nat.le_trans (lip x y hxy) (Nat.succ_le_succ (ih y hy))
  exact ⟨reaches _ u rfl, fun k hk hw => (Nat.not_le_of_gt hk) (bound k u hw)⟩

/-- A walk of length k gives an upper bound for a certified shortest distance. -/
private theorem distance_le_walk {n d k : Nat} {u w : Vertex n}
    (hd : IsDistance n u w d) (hw : Walk n k u w) : d ≤ k := by
  by_cases h : k < d
  · exact False.elim (hd.2 k h hw)
  · omega

private theorem edge_distance_le {n d e : Nat} {u v w : Vertex n}
    (uv : edge n u v = true) (hu : IsDistance n u w d) (hv : IsDistance n v w e) :
    d ≤ e + 1 :=
  distance_le_walk hu ⟨v, uv, hv.1⟩

private theorem edge_comm (n : Nat) (u v : Vertex n) : edge n u v = edge n v u := by
  simp only [edge, Nat.min_comm v.val u.val, Nat.max_comm v.val u.val]

/-- In a triangle the three distances to any fixed landmark cannot all differ. -/
private theorem triangle_rules_out_singleton {n : Nat} (a b c : Vertex n)
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (eab : edge n a b = true) (ebc : edge n b c = true) (eac : edge n a c = true)
    (w : Vertex n) : ¬ Resolves n [w] := by
  intro h
  have separate (u v : Vertex n) (huv : u ≠ v) : Separates n w u v := by
    obtain ⟨z, hz, hs⟩ := h u v huv
    rwa [List.mem_singleton.mp hz] at hs
  obtain ⟨da, db, ha, hb, h₁⟩ := separate a b ab
  obtain ⟨db', dc, hb', hc, h₂⟩ := separate b c bc
  obtain ⟨da', dc', ha', hc', h₃⟩ := separate a c ac
  have := distance_unique hb hb'
  have := distance_unique ha ha'
  have := distance_unique hc hc'
  have := edge_distance_le eab ha hb
  have := edge_distance_le ebc hb hc
  have := edge_distance_le eac ha hc
  have := edge_distance_le ((edge_comm n a b).symm.trans eab) hb ha
  have := edge_distance_le ((edge_comm n b c).symm.trans ebc) hc hb
  have := edge_distance_le ((edge_comm n a c).symm.trans eac) hc ha
  omega

/-- Every rising sun with n ≥ 3 contains the triangle on core vertices 0,1
and the cap numbered n. This forces every resolving set to have size ≥ 2. -/
theorem two_le_resolving_length {n : Nat} (hn : 3 ≤ n) (ws : List (Vertex n))
    (hres : Resolves n ws) : 2 ≤ ws.length := by
  let a : Vertex n := ⟨0, by omega⟩
  let b : Vertex n := ⟨1, by omega⟩
  let c : Vertex n := ⟨n, by omega⟩
  have ab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a, b] at this
  have bc : b ≠ c := by intro h; have := congrArg Fin.val h; simp [b, c] at this; omega
  have ac : a ≠ c := by intro h; have := congrArg Fin.val h; simp [a, c] at this; omega
  have eab : edge n a b = true := by simp [edge, a, b, show 1 < n by omega]
  have ebc : edge n b c = true := by
    simp [edge, b, c, Nat.min_eq_left (show 1 ≤ n by omega),
      Nat.max_eq_right (show 1 ≤ n by omega), show 1 < n by omega]
  have eac : edge n a c = true := by simp [edge, a, c, show 0 < n by omega]
  cases ws with
  | nil =>
    obtain ⟨_, hw, _⟩ := hres a b ab
    cases hw
  | cons w tail =>
    cases tail with
    | nil => exact False.elim (triangle_rules_out_singleton a b c ab bc ac eab ebc eac w hres)
    | cons v rest => simp

/-- Two certified distances with jointly injective coordinates yield the exact
metric dimension, using the triangle for the matching lower bound. -/
theorem dimension_two_of_potentials {n : Nat} (hn : 3 ≤ n) (a b : Vertex n)
    (hab : a ≠ b) (f g : Vertex n → Nat)
    (hf : ∀ u, IsDistance n u a (f u)) (hg : ∀ u, IsDistance n u b (g u))
    (hinj : ∀ u v, f u = f v → g u = g v → u = v) : HasMetricDimension n 2 := by
  have hres : Resolves n [a, b] := by
    intro u v huv
    by_cases heq : f u = f v
    · exact ⟨b, by simp, g u, g v, hg u, hg v, fun he => huv (hinj u v heq he)⟩
    · exact ⟨a, by simp, f u, f v, hf u, hf v, heq⟩
  exact ⟨⟨[a, b], by simp [hab], rfl, hres⟩, fun ws _ => two_le_resolving_length hn ws⟩

end MathClaims.RisingSun
