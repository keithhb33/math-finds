# Conjecture on the existence of a non-trivial perfect square sum of modular remainders over divisors

For any natural number $x \in \mathbb{N}_{\ge 2}$, let $\mathcal{D}(y)$ denote the set of all positive divisors of a natural number $y$.

I have been investigating a property involving the summation of $x \pmod d$ evaluated across all divisors $d$ of a chosen smaller integer $y < x$. Specifically, let us define the function $S(x, y)$ as:

$$S(x, y) = \sum_{d \in \mathcal{D}(y)} (x \bmod d)$$

### The Conjecture
Exclude the trivial perfect squares $0$ and $1$ (i.e., we require $S(x, y) > 1$). For any integer $x > 13$, there **always exists** at least one strictly smaller natural number $y$ ($1 \le y < x$) such that $S(x, y)$ is a perfect square.

$$\forall x \in \mathbb{N}_{> 13}, \exists y \in \mathbb{N} \setminus \{0\} \text{ such that } y < x \text{ and } S(x, y) = k^2 \text{ for some } k \in \mathbb{N}_{\ge 2}$$

### Empirical Verification
I checked this property exhaustively using a computer script against the first **10,000,000** natural numbers.

The search yielded a completely finite and isolated set of exceptions at the absolute beginning of the number line. The only numbers that completely fail to produce a non-trivial perfect square sum are:

$$\mathcal{E} = \{2, 3, 4, 5, 6, 13\}$$

For every single integer from $x = 14$ up to $x = 10,000,000$, a valid $y$ was successfully found. For example:
* For $x = 7$, choosing $y = 6 \implies \mathcal{D}(6)=\{1, 2, 3, 6\}$. This gives $(7\%1)+(7\%2)+(7\%3)+(7\%6) = 0 + 1 + 1 + 1 = 4 = 2^2$.
* For $x = 11$, choosing $y = 4 \implies \mathcal{D}(4)=\{1, 2, 4\}$. This gives $(11\%1)+(11\%2)+(11\%4) = 0 + 1 + 3 = 4 = 2^2$.

### Questions
1. Is this a known property or corollary of modular density functions, or is there an existing name for the arithmetic function $S(x,y)$ when summed over divisor sets?
2. How would one go about a formal proof showing that the exception set $\mathcal{E}$ is bounded and strictly finite? (It seems that evaluating small choices like $y=4$ or $y=6$ handles the parity of larger $x$ systematically, but I would love to see a rigorous approach).
