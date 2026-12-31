import Mathlib.Data.Int.Basic

/- Auxiliary arithmetic over the integers. Each theorem is separate from the physical interpretation. -/
namespace SupplementIntegerChecks

theorem compatibility1 (a : ℤ) : (max a a) = a := by omega
theorem compatibility2 (a b : ℤ) : ((a + b) - a) = b := by omega
theorem compatibility3 (a b : ℤ) : ((a + b) + (a - b)) = (a + a) := by omega
theorem compatibility4 (a b : ℤ) : ((a + b) - (a - b)) = (b + b) := by omega
theorem compatibility5 (a b c : ℤ) : ((a + b) - (b + c)) = (a - c) := by omega
theorem compatibility6 (a b c : ℤ) : ((a + b) + (b - c)) = (((a + b) + b) - c) := by omega
theorem compatibility7 (a b c : ℤ) : ((a + b) + c) = ((a + c) + b) := by omega
theorem compatibility8 (a b c : ℤ) : ((a + b) + c) = ((b + a) + c) := by omega
theorem compatibility9 (a b c : ℤ) : (((a + b) - c) - b) = (a - c) := by omega
theorem compatibility10 (a b c d : ℤ) : ((a + b) + (c + d)) = (((a + b) + c) + d) := by omega
theorem compatibility11 (a b c d : ℤ) : ((a + b) + (c + d)) = ((a + c) + (b + d)) := by omega
theorem compatibility12 (a b c d : ℤ) : ((a + b) - (c + d)) = ((a - c) + (b - d)) := by omega
theorem compatibility13 (a b c d : ℤ) : ((a + b) - (c + d)) = ((a - d) + (b - c)) := by omega
theorem compatibility14 (a b x y : ℤ) : ((a + b) - (x + y)) = ((a - x) + (b - y)) := by omega
theorem compatibility15 (a b : ℤ) : ((a - b) + (a - b)) = ((a + a) - (b + b)) := by omega
theorem compatibility16 (a b : ℤ) : ((a - b) + b) = a := by omega
theorem compatibility17 (a b : ℤ) : ((a - b) - (b - a)) = ((a - b) + (a - b)) := by omega
theorem compatibility18 (a b c : ℤ) : ((a - b) + (b - c)) = (a - c) := by omega
theorem compatibility19 (a b c d : ℤ) : (((a - b) + (b - c)) + (c - d)) = (a - d) := by omega
theorem compatibility20 (a b c d : ℤ) : ((((a - b) + (b - c)) + (c - d)) + (d - a)) = (a - a) := by omega
theorem compatibility21 (a b c : ℤ) : ((a - b) - c) = (a - (b + c)) := by omega
theorem compatibility22 (a b c : ℤ) : ((a - b) - (c - b)) = (a - c) := by omega
theorem compatibility23 (a b c d : ℤ) : ((a - b) + (c - d)) = ((a + c) - (b + d)) := by omega
theorem compatibility24 (a b c d : ℤ) : ((a - b) - (c - d)) = ((a - c) - (b - d)) := by omega
theorem compatibility25 (a b c d : ℤ) : ((a - b) - (c - d)) = ((a + d) - (b + c)) := by omega
theorem compatibility26 (a b q : ℤ) : ((a - b) + (q + b)) = (a + q) := by omega
theorem compatibility27 (a b : ℤ) : (max a b) = (max b a) := by omega
theorem compatibility28 (a b c : ℤ) : ((max a b) + c) = (max (a + c) (b + c)) := by omega
theorem compatibility29 (a b c : ℤ) : ((max a b) - c) = (max (a - c) (b - c)) := by omega
theorem compatibility30 (a b c : ℤ) : (max (max a b) c) = (max a (max b c)) := by omega
theorem compatibility31 (a b c d e f : ℤ) : ((max (max a b) c) + (max (max d e) f)) = (max (max ((max a b) + (max d e)) ((max a b) + f)) (max (c + (max d e)) (c + f))) := by omega
theorem compatibility32 (a b c d : ℤ) : ((max a b) + (max c d)) = (max (max (a + c) (a + d)) (max (b + c) (b + d))) := by omega
theorem compatibility33 (a b c d : ℤ) : ((max a b) + (max c d)) = (max (max (a + c) (b + c)) (max (a + d) (b + d))) := by omega
theorem compatibility34 (a b c d : ℤ) : (max (max a b) (max c d)) = (max (max a c) (max b d)) := by omega
theorem compatibility35 (a b c : ℤ) : (a + (max b c)) = (max (a + b) (a + c)) := by omega
theorem compatibility36 (a c x : ℤ) : ((a + c) - (x + c)) = (a - x) := by omega
theorem compatibility37 (a d g : ℤ) : ((a + g) - (a + d)) = (g - d) := by omega
theorem compatibility38 (a d g k : ℤ) : ((a + g) + (k - d)) = ((a + k) + (g - d)) := by omega
theorem compatibility39 (a b x : ℤ) : ((a + x) + b) = ((b + x) + a) := by omega
theorem compatibility40 (a b x : ℤ) : ((a + x) - b) = ((a - b) + x) := by omega
theorem compatibility41 (a b x : ℤ) : ((a + x) - (b + x)) = (a - b) := by omega
theorem compatibility42 (a b x : ℤ) : ((a + x) - (b + x)) = ((a - b) + (x - x)) := by omega
theorem compatibility43 (a b x y : ℤ) : ((a + x) + (b + y)) = ((a + y) + (b + x)) := by omega
theorem compatibility44 (a x y : ℤ) : ((a + x) - (x + y)) = (a - y) := by omega
theorem compatibility45 (a b x : ℤ) : ((a - x) + (x - b)) = (a - b) := by omega
theorem compatibility46 (a b c : ℤ) : ((b - a) + (c - b)) = (c - a) := by omega
theorem compatibility47 (b d g k : ℤ) : (((k + b) + (g + b)) - ((d + b) + b)) = ((k + g) - d) := by omega
theorem compatibility48 (h m n : ℤ) : ((m + h) - n) = ((m - n) + h) := by omega
theorem compatibility49 (h m n : ℤ) : ((m + h) - (n + h)) = ((m - n) + (h - h)) := by omega
theorem compatibility50 (i m n : ℤ) : ((m + i) - (n + i)) = ((m - n) + (i - i)) := by omega
theorem compatibility51 (h m n : ℤ) : ((m - n) + h) = ((m + h) - n) := by omega
theorem compatibility52 (x y z : ℤ) : ((x - y) + (y - z)) = (x - z) := by omega
theorem compatibility53 (x z : ℤ) : ((x - z) - (x + z)) = ((x - x) - (z + z)) := by omega
theorem compatibility54 (x y z : ℤ) : ((x - z) + (y + z)) = (x + y) := by omega

theorem composition1 (a b : ℤ) : ((a + b) + (a + b)) = ((a + a) + (b + b)) := by omega
theorem composition2 (a b : ℤ) : ((a + b) - b) = a := by omega
theorem composition3 (a b c : ℤ) : ((a + b) + c) = (a + (b + c)) := by omega
theorem composition4 (a b c : ℤ) : ((a + b) - c) = ((a - c) + b) := by omega
theorem composition5 (a b c d : ℤ) : ((a + b) + (c + d)) = ((a + c) + (b + d)) := by omega
theorem composition6 (a b : ℤ) : ((a - b) + (a - b)) = ((a + a) - (b + b)) := by omega

theorem dynamics1 (a b c : ℤ) : ((a + b) + c) = (a + (b + c)) := by omega
theorem dynamics2 (a b c d : ℤ) : ((a + b) + (c + d)) = ((a + c) + (b + d)) := by omega
theorem dynamics3 (a b c d : ℤ) : ((a - b) + (c - d)) = ((a + c) - (b + d)) := by omega
theorem dynamics4 (a b : ℤ) : (max a b) = (max b a) := by omega
theorem dynamics5 (a b c d : ℤ) : (a + (b + (c + d))) = ((a + b) + (c + d)) := by omega
theorem dynamics6 (a b f g : ℤ) : ((a + f) + (b + g)) = ((a + b) + (f + g)) := by omega
theorem dynamics7 (a h : ℤ) : ((a + h) - (a - h)) = ((a + h) + (h - a)) := by omega
theorem dynamics8 (a b x : ℤ) : ((a + x) + b) = (a + (b + x)) := by omega
theorem dynamics9 (a b x y : ℤ) : ((a + x) + (b + y)) = ((a + b) + (x + y)) := by omega
theorem dynamics10 (a b c x y : ℤ) : (((a + x) + (b + y)) + c) = ((a + (b + x)) + (c + y)) := by omega
theorem dynamics11 (a b x y : ℤ) : ((a + x) - (b + y)) = ((a - b) + (x - y)) := by omega
theorem dynamics12 (a x : ℤ) : ((a + x) - x) = a := by omega
theorem dynamics13 (a b x : ℤ) : ((a - x) + (b + x)) = (a + b) := by omega
theorem dynamics14 (a b c x y : ℤ) : (((a - x) + ((b + x) - y)) + (c + y)) = ((a + b) + c) := by omega
theorem dynamics15 (a b c x z : ℤ) : (((a - x) + ((b + x) - z)) + (c + z)) = (a + (b + c)) := by omega
theorem dynamics16_counterexample : ∃ a b x : ℤ, ((a - x) + (b - x)) ≠ (a + b) := by
  exact ⟨0, 0, 1, by decide⟩
theorem dynamics17 (a x : ℤ) : (a + (x - x)) = a := by omega
theorem dynamics18 (a b y z : ℤ) : ((a + y) + (b + z)) = ((a + b) + (z + y)) := by omega
theorem dynamics19 (a b c : ℤ) : ((c + c) - (a + b)) = ((c - a) + (c - b)) := by omega
theorem dynamics20 (f g m w : ℤ) : ((f - w) + ((m + w) + g)) = (((f - w) + (m + w)) + g) := by omega
theorem dynamics21 (f u w : ℤ) : (f + (w + u)) = ((f + w) + u) := by omega
theorem dynamics22 (f g q w : ℤ) : ((g + f) + (q + w)) = ((g + q) + (f + w)) := by omega
theorem dynamics23 (f g q : ℤ) : ((g - f) - q) = (g - (f + q)) := by omega
theorem dynamics24 (f g q x y z : ℤ) : ((g + x) - ((f + y) + (q + z))) = ((g - (f + q)) + (x - (y + z))) := by omega
theorem dynamics25 (g m w : ℤ) : (m + (w + g)) = ((m + w) + g) := by omega
theorem dynamics26 (p q : ℤ) : ((p - p) + (q - q)) = ((p + q) - (p + q)) := by omega
theorem dynamics27 (a b p q : ℤ) : ((p + q) + (a + b)) = ((p + a) + (q + b)) := by omega
theorem dynamics28 (p q u v : ℤ) : ((p + u) + (q + v)) = ((p + q) + (u + v)) := by omega
theorem dynamics29 (a b r s : ℤ) : ((r + a) + (s + b)) = ((r + s) + (a + b)) := by omega
theorem dynamics30 (p q x y : ℤ) : ((x + p) + (y + q)) = ((x + y) + (p + q)) := by omega

theorem exchange1 (a b : ℤ) : ((a + b) - (a + b)) = (a - a) := by omega
theorem exchange2 (a b c : ℤ) : (((a + b) + (a + c)) - (b + c)) = (a + a) := by omega
theorem exchange3 (a b c : ℤ) : ((a + b) - (a + c)) = (b - c) := by omega
theorem exchange4 (a b c : ℤ) : ((a + b) + c) = (a + (b + c)) := by omega
theorem exchange5 (a b c d : ℤ) : (((a + b) + c) + d) = (a + (b + (c + d))) := by omega
theorem exchange6 (a b c : ℤ) : ((a + b) - c) = ((a - c) + b) := by omega
theorem exchange7 (a b c : ℤ) : ((a + b) - (c - b)) = (((a + b) + b) - c) := by omega
theorem exchange8 (a b c d : ℤ) : ((a + b) + (c + d)) = ((a + c) + (b + d)) := by omega
theorem exchange9 (a b : ℤ) : ((a - b) + b) = a := by omega
theorem exchange10 (a b c : ℤ) : ((a - b) + (b - c)) = (a - c) := by omega
theorem exchange11 (a b c : ℤ) : ((a - b) + c) = ((a + c) - b) := by omega
theorem exchange12 (a b c : ℤ) : ((a - b) - c) = (a - (b + c)) := by omega
theorem exchange13 (a b c : ℤ) : ((a - b) + (c + b)) = (a + c) := by omega
theorem exchange14 (a b c d : ℤ) : ((a - b) + (c - d)) = ((a + c) - (b + d)) := by omega
theorem exchange15 (a b c : ℤ) : ((a - c) + (b - c)) = ((a + b) - (c + c)) := by omega

theorem extension1 (a b : ℤ) : ((a + b) - (a + b)) = (a - a) := by omega
theorem extension2 (a b c : ℤ) : ((a + b) - (b + c)) = (a - c) := by omega
theorem extension3 (a b c : ℤ) : ((a + b) + c) = (a + (b + c)) := by omega
theorem extension4 (a b c d : ℤ) : ((a + b) + (c + d)) = ((a + c) + (b + d)) := by omega
theorem extension5 (a b c : ℤ) : ((a - b) - c) = (a - (b + c)) := by omega
theorem extension6 (a b c d : ℤ) : ((a + c) + (b + d)) = ((a + b) + (c + d)) := by omega
theorem extension7 (a b c d : ℤ) : ((a + c) - (b + d)) = ((a - b) + (c - d)) := by omega
theorem extension8 (a b c d : ℤ) : ((b + d) + (a + c)) = ((b + a) + (d + c)) := by omega
theorem extension9 (u v x y : ℤ) : ((x + y) + (u - v)) = ((x + u) + (y - v)) := by omega
theorem extension10 (u v x y : ℤ) : ((x + y) + (u - v)) = (((x + y) + u) - v) := by omega
theorem extension11 (x y : ℤ) : ((x + y) + (x - y)) = ((x + x) + (y - y)) := by omega
theorem extension12 (a y : ℤ) : ((y - a) + (y + a)) = (y + y) := by omega
theorem extension13 (a y z : ℤ) : ((y + z) - (y - a)) = (z + a) := by omega
theorem extension14 (y z : ℤ) : ((y + z) + (y + z)) = ((y + y) + (z + z)) := by omega
theorem extension15 (y z : ℤ) : ((y + z) - (y - (z + (z + z)))) = ((z + z) + (z + z)) := by omega
theorem extension16 (z : ℤ) : ((z + z) + (z + z)) = (z + (z + (z + z))) := by omega

theorem forward1 (a b c : ℤ) : ((a + b) + c) = ((a + c) + b) := by omega
theorem forward2 (a b c d e : ℤ) : (((a + b) + c) + (d + e)) = ((a + b) + ((c + d) + e)) := by omega
theorem forward3 (a b c : ℤ) : ((a + b) - c) = (a + (b - c)) := by omega
theorem forward4 (a b c : ℤ) : ((a + b) - c) = ((a - c) + b) := by omega
theorem forward5 (a b c d : ℤ) : (((a + b) - c) - d) = ((a + b) - (c + d)) := by omega
theorem forward6 (a b c d : ℤ) : ((a + b) + (c + d)) = ((a + c) + (b + d)) := by omega

theorem geometry1 (a b : ℤ) : (a + b) = (b + a) := by omega
theorem geometry2 (a b : ℤ) : (((a + b) - a) - b) = ((a + b) - (a + b)) := by omega
theorem geometry3 (a b : ℤ) : (((a + b) - a) - b) = (((a + b) - b) - a) := by omega
theorem geometry4 (a b : ℤ) : (((a + b) - a) - b) = ((a + b) - (b + a)) := by omega
theorem geometry5 (a b : ℤ) : ((a + b) + (a - b)) = (a + a) := by omega
theorem geometry6 (a b : ℤ) : (((a + b) - b) - a) = (a - a) := by omega
theorem geometry7 (a b c : ℤ) : ((a + b) + c) = (a + (b + c)) := by omega
theorem geometry8 (a b c d : ℤ) : ((a + b) - (c + d)) = ((a - c) + (b - d)) := by omega
theorem geometry9 (a b c d : ℤ) : ((a + c) + (b + d)) = ((a + b) + (c + d)) := by omega
theorem geometry10 (a b x : ℤ) : ((x + a) + b) = (x + (a + b)) := by omega
theorem geometry11 (a b x : ℤ) : ((x + a) + b) = ((x + b) + a) := by omega

theorem normalization1 (a n v : ℤ) : (a - (v + n)) = (a - (n + v)) := by omega
theorem normalization2 (b n w : ℤ) : ((b + n) - (w + n)) = (b - w) := by omega
theorem normalization3 (b n w : ℤ) : ((b + n) - (w + n)) = ((b - w) + (n - n)) := by omega
theorem normalization4 (a g n : ℤ) : ((g - n) + (a + n)) = (g + a) := by omega
theorem normalization5 (a g n : ℤ) : ((g - n) + (a + n)) = ((g + a) + (n - n)) := by omega
theorem normalization6 (g i n : ℤ) : ((g - n) + (i + n)) = (g + i) := by omega
theorem normalization7 (g i n : ℤ) : ((g - n) + (i + n)) = ((g + i) + (n - n)) := by omega
theorem normalization8 (g i n : ℤ) : ((g - n) + (i + n)) = ((g - n) + (n + i)) := by omega
theorem normalization9 (g n : ℤ) : ((g - n) + n) = g := by omega
theorem normalization10 (g i n : ℤ) : ((g - n) + (n + i)) = (g + i) := by omega
theorem normalization11 (g n r : ℤ) : (((g - n) + r) + n) = (((g - n) + n) + r) := by omega
theorem normalization12 (g n r : ℤ) : ((g - n) + (r + n)) = (((g - n) + r) + n) := by omega
theorem normalization13 (g n r : ℤ) : ((g - n) + (r + n)) = (g + r) := by omega
theorem normalization14 (g n r : ℤ) : ((g - n) + (r + n)) = ((g + r) + (n - n)) := by omega
theorem normalization15 (g n p r : ℤ) : ((g - n) + (max (r + n) (p + n))) = ((g - n) + ((max r p) + n)) := by omega
theorem normalization16 (g n p r : ℤ) : ((g - n) + (max (r + n) (p + n))) = (g + (max r p)) := by omega
theorem normalization17 (g n p r : ℤ) : ((g - n) + ((max r p) + n)) = ((g + (max r p)) + (n - n)) := by omega
theorem normalization18 (g n r : ℤ) : ((g + r) + (n - n)) = ((g + r) + (r - r)) := by omega
theorem normalization19 (i k : ℤ) : ((i + (k + k)) - (k + k)) = i := by omega
theorem normalization20 (i k : ℤ) : ((i + (k + k)) + ((k + k) - i)) = ((k + k) + (k + k)) := by omega
theorem normalization21 (i s : ℤ) : ((i + s) - s) = i := by omega
theorem normalization22 (i s : ℤ) : ((i + s) + (s - i)) = (s + s) := by omega
theorem normalization23 (i k : ℤ) : (((k + k) - i) - (k + k)) = ((k + k) - (i + (k + k))) := by omega
theorem normalization24 (i k : ℤ) : ((k + k) - (i + (k + k))) = ((i - i) - i) := by omega
theorem normalization25 (i m n : ℤ) : ((m + i) - (n + i)) = ((m - n) + (i - i)) := by omega
theorem normalization26 (i j m n : ℤ) : ((m + i) - (n + j)) = ((m - n) + (i - j)) := by omega
theorem normalization27 (m n p : ℤ) : ((m - n) + p) = ((m + p) - n) := by omega
theorem normalization28 (m n p : ℤ) : ((m - n) - p) = (m - (n + p)) := by omega
theorem normalization29 (m n p q : ℤ) : ((m - n) + (p - q)) = ((m + p) - (n + q)) := by omega
theorem normalization30 (m n p t : ℤ) : ((m - n) - (p - t)) = ((m - p) - (n - t)) := by omega
theorem normalization31 (m n p q : ℤ) : ((m + p) - (n + q)) = ((m - n) + (p - q)) := by omega
theorem normalization32 (g n : ℤ) : ((n + g) - g) = n := by omega
theorem normalization33 (g n : ℤ) : (n - n) = (g - g) := by omega
theorem normalization34 (n t v : ℤ) : ((n + t) - v) = (n + (t - v)) := by omega
theorem normalization35 (n s t v : ℤ) : (((n + t) - v) + s) = ((n + s) + (t - v)) := by omega
theorem normalization36 (n t v : ℤ) : ((n - v) + t) = ((n + t) - v) := by omega
theorem normalization37 (n p r : ℤ) : (max (r + n) (p + n)) = ((max r p) + n) := by omega
theorem normalization38 (b s : ℤ) : ((s - b) + b) = s := by omega
theorem normalization39 (b s : ℤ) : ((s - b) + (b - s)) = (b - b) := by omega
theorem normalization40 (b s : ℤ) : ((s - b) + (b - s)) = (s - s) := by omega
theorem normalization41 (i s : ℤ) : ((s - i) - s) = (s - (i + s)) := by omega
theorem normalization42 (i s : ℤ) : ((s - i) - s) = ((s - s) - i) := by omega
theorem normalization43 (i s : ℤ) : (s - (i + s)) = ((s - s) - i) := by omega
theorem normalization44 (i s : ℤ) : ((s + s) - (i + s)) = (s - i) := by omega
theorem normalization45 (n s t v : ℤ) : ((v + t) + (n + s)) = ((v + n) + (t + s)) := by omega
theorem normalization46 (s t v : ℤ) : ((v - t) + s) = (v + (s - t)) := by omega
theorem normalization47 (x y : ℤ) : ((x - y) - y) = (x - (y + y)) := by omega
theorem normalization48 (n x y : ℤ) : (x + (y + n)) = (x + (n + y)) := by omega
theorem normalization49 (x y z : ℤ) : (x - (y - z)) = ((x + z) - y) := by omega
theorem normalization50 (n x y : ℤ) : ((y + n) - (x + n)) = (y - x) := by omega
theorem normalization51 (n x y : ℤ) : ((y + n) - (x + n)) = ((y - x) + (n - n)) := by omega
theorem normalization52 (n x y : ℤ) : ((y - x) + (n - n)) = (y - x) := by omega
theorem normalization53 (x y : ℤ) : ((y - x) + (y - x)) = ((y + y) - (x + x)) := by omega

theorem optical1 (a b c d : ℤ) : ((a + b) + (c + d)) = ((a + c) + (b + d)) := by omega
theorem optical2 (a b : ℤ) : ((b + b) - a) = ((b - a) + b) := by omega
theorem optical3 (a b c : ℤ) : (((b + b) - a) - c) = ((b - a) - (c - b)) := by omega
theorem optical4 (a b c : ℤ) : ((c + a) - (b + b)) = ((a + c) - (b + b)) := by omega
theorem optical5 (a b c : ℤ) : ((c + a) - (b + b)) = ((c - b) + (a - b)) := by omega
theorem optical6 (a b c : ℤ) : ((c - b) - (b - a)) = ((c + a) - (b + b)) := by omega
theorem optical7 (c d e f : ℤ) : ((c + d) - (e + f)) = ((c - e) + (d - f)) := by omega
theorem optical8 (x y z : ℤ) : ((x + y) - (z + y)) = (x - z) := by omega
theorem optical9 (a b z : ℤ) : ((z + a) + b) = (z + (a + b)) := by omega
theorem optical10 (a b z : ℤ) : ((z + a) + b) = ((z + b) + a) := by omega
theorem optical11 (a b z : ℤ) : ((z - a) - b) = (z - (a + b)) := by omega

theorem reconstruction1 (a b : ℤ) : (((a + a) + (b + b)) - ((a + b) + (a + b))) = ((a - a) + (a - a)) := by omega
theorem reconstruction2 (a b : ℤ) : (a + b) = (b + a) := by omega
theorem reconstruction3 (a b : ℤ) : ((a + b) - (a + b)) = (a - a) := by omega
theorem reconstruction4 (a b : ℤ) : ((a + b) - b) = a := by omega
theorem reconstruction5 (a b c : ℤ) : ((a + b) + c) = (a + (b + c)) := by omega
theorem reconstruction6 (a b c : ℤ) : ((a + b) + c) = ((a + c) + b) := by omega
theorem reconstruction7 (a b c : ℤ) : ((a + b) + c) = ((b + c) + a) := by omega
theorem reconstruction8 (a b c : ℤ) : ((a + b) + c) = ((c + a) + b) := by omega
theorem reconstruction9 (a b c : ℤ) : ((a + b) - c) = ((a - c) + b) := by omega
theorem reconstruction10 (a b c : ℤ) : ((a + b) - (c + b)) = (a - c) := by omega
theorem reconstruction11 (a b c : ℤ) : ((a + b) - (c - b)) = ((a + (b + b)) - c) := by omega
theorem reconstruction12 (a b c d : ℤ) : ((a + b) + (c + d)) = ((a + c) + (b + d)) := by omega
theorem reconstruction13 (a b c d : ℤ) : ((a + b) + (c + d)) = ((b + c) + (d + a)) := by omega
theorem reconstruction14 (a b c d : ℤ) : ((a + b) + (c + d)) = ((c + d) + (a + b)) := by omega
theorem reconstruction15 (a b c d : ℤ) : ((a + b) - (c + d)) = ((a - c) + (b - d)) := by omega
theorem reconstruction16 (a b c d : ℤ) : ((a + b) + (c - d)) = (((a + b) + c) - d) := by omega
theorem reconstruction17 (a b : ℤ) : ((a - b) + b) = a := by omega
theorem reconstruction18 (a b : ℤ) : ((a - b) + (b - a)) = (a - a) := by omega
theorem reconstruction19 (a b : ℤ) : ((a - b) + (b - a)) = (b - b) := by omega
theorem reconstruction20 (a b c : ℤ) : ((a - b) + (c - b)) = ((a + c) - (b + b)) := by omega
theorem reconstruction21 (a b c d : ℤ) : ((a - b) + (c - d)) = ((a + c) - (b + d)) := by omega
theorem reconstruction22 (a b c : ℤ) : ((max a b) - c) = (max (a - c) (b - c)) := by omega
theorem reconstruction23 (a b c : ℤ) : ((a + (b + c)) - c) = (a + b) := by omega
theorem reconstruction24 (a b c d : ℤ) : ((a + (b + c)) + d) = (a + ((b + d) + c)) := by omega
theorem reconstruction25 (a b c : ℤ) : ((a + c) - (b + c)) = (a - b) := by omega
theorem reconstruction26 (a b k : ℤ) : ((a + k) - b) = ((a - b) + k) := by omega
theorem reconstruction27 (a b k : ℤ) : ((a + k) - (b + k)) = (a - b) := by omega
theorem reconstruction28 (a b x : ℤ) : ((a + x) + (b - x)) = (a + b) := by omega
theorem reconstruction29 (a x y : ℤ) : ((a - x) - y) = (a - (x + y)) := by omega
theorem reconstruction30 (a x y : ℤ) : (a - (x - y)) = ((a - x) + y) := by omega
theorem reconstruction31 (a b : ℤ) : ((b - a) + (a - b)) = (a - a) := by omega
theorem reconstruction32 (a b c : ℤ) : ((b - a) + (c - b)) = (c - a) := by omega
theorem reconstruction33 (a b c d : ℤ) : (((b - a) + (c - b)) + (d - c)) = (d - a) := by omega
theorem reconstruction34 (a b c : ℤ) : ((b - c) - (a - c)) = (b - a) := by omega
theorem reconstruction35 (b h : ℤ) : (b - (h + h)) = ((b - h) - h) := by omega
theorem reconstruction36 (b h : ℤ) : ((b - (h + h)) + (h + h)) = b := by omega
theorem reconstruction37 (b r t : ℤ) : ((b + t) + r) = (b + (t + r)) := by omega
theorem reconstruction38 (b r t : ℤ) : (((b + t) + r) - b) = (t + r) := by omega
theorem reconstruction39 (a b c : ℤ) : ((c - a) - (b - a)) = (c - b) := by omega
theorem reconstruction40 (e h : ℤ) : ((e + h) - (e - h)) = (h + h) := by omega
theorem reconstruction41 (e h k : ℤ) : ((e + h) + (e + k)) = ((e + e) + (h + k)) := by omega
theorem reconstruction42 (e h k : ℤ) : (max (e + h) (e + k)) = (e + (max h k)) := by omega
theorem reconstruction43 (e f s : ℤ) : ((e - s) + f) = ((e + f) - s) := by omega
theorem reconstruction44 (g h : ℤ) : ((g + g) - (h + h)) = ((g - h) + (g - h)) := by omega
theorem reconstruction45 (a b m : ℤ) : (max (m + a) (m + b)) = (m + (max a b)) := by omega
theorem reconstruction46 (m n : ℤ) : ((m + m) - (n + n)) = ((m - n) + (m - n)) := by omega
theorem reconstruction47 (m n : ℤ) : ((m + (n - n)) - m) = (n - n) := by omega
theorem reconstruction48 (s x y : ℤ) : (s + (x - y)) = ((s + x) - y) := by omega
theorem reconstruction49 (r t : ℤ) : ((t + r) + (t - r)) = (t + t) := by omega
theorem reconstruction50 (r t : ℤ) : ((t - r) + (t + r)) = (t + t) := by omega
theorem reconstruction51 (a b x : ℤ) : (max (x + a) (x + b)) = (x + (max a b)) := by omega
theorem reconstruction52 (p x y : ℤ) : ((x + p) - (y + p)) = (x - y) := by omega
theorem reconstruction53 (x y z : ℤ) : ((y - x) + (z - y)) = (z - x) := by omega
theorem reconstruction54 (p q z : ℤ) : ((z + p) + q) = ((z + q) + p) := by omega
theorem reconstruction55 (p q z : ℤ) : ((z + p) - q) = (z + (p - q)) := by omega
theorem reconstruction56 (p q z : ℤ) : ((z + p) - (z + q)) = (p - q) := by omega

end SupplementIntegerChecks
