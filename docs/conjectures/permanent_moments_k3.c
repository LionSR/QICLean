#include <stdio.h>
#include <stdlib.h>
#include <math.h>
/* R(3,t) = E (3t)! / (6^{2t} t!^6), E = sum_A N(A)^2 prod a_ij!,
   A_{eo} = u_e + w_o, representative with min(w) = 0,
   N(A) = sum_{s=0}^{min u} t! / (prod (u-s)! prod (w+s)!). */
int main(int argc, char **argv) {
  int T = atoi(argv[1]);
  int M = 4 * T + 10;
  long double *lf = malloc(sizeof(long double) * M);
  lf[0] = 0; for (int i = 1; i < M; i++) lf[i] = lf[i-1] + logl((long double)i);
  for (int t = 1; t <= T; t++) {
    long double big = -1e300L, acc = 0; /* sum exp(x - big) */
    int u[3], w[3];
    for (u[0] = 0; u[0] <= t; u[0]++)
    for (u[1] = 0; u[0] + u[1] <= t; u[1]++)
    for (u[2] = 0; u[0] + u[1] + u[2] <= t; u[2]++) {
      int rest = t - u[0] - u[1] - u[2];
      for (w[0] = 0; w[0] <= rest; w[0]++)
      for (w[1] = 0; w[0] + w[1] <= rest; w[1]++) {
        w[2] = rest - w[0] - w[1];
        if (w[0] != 0 && w[1] != 0 && w[2] != 0) continue;
        int mu = u[0] < u[1] ? u[0] : u[1]; if (u[2] < mu) mu = u[2];
        /* log N(A) via log-sum-exp over s */
        long double nb = -1e300L, na = 0;
        for (int s = 0; s <= mu; s++) {
          long double x = lf[t] - lf[u[0]-s] - lf[u[1]-s] - lf[u[2]-s] - lf[w[0]+s] - lf[w[1]+s] - lf[w[2]+s];
          if (x > nb) { na = na * expl(nb - x) + 1; nb = x; } else na += expl(x - nb);
        }
        long double logN = nb + logl(na);
        long double lw = 0;
        for (int e = 0; e < 3; e++) for (int o = 0; o < 3; o++) lw += lf[u[e] + w[o]];
        long double x = 2 * logN + lw;
        if (x > big) { acc = acc * expl(big - x) + 1; big = x; } else acc += expl(x - big);
      }
    }
    long double logE = big + logl(acc);
    long double logref = 2 * t * logl(6.0L) + 6 * lf[t] - lf[3 * t];
    printf("%d %.12Lf\n", t, expl(logE - logref));
    fflush(stdout);
  }
  return 0;
}
