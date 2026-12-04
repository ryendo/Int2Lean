function intlab_product(path)
% Run from the repository root with INTLAB initialized or Octave interval loaded.
% addpath('interop/intlab', 'examples'); intlab_product('product.toml')
a = infsup([1, -1], [2, 1]);
b = infsup([2; 3], [2; 3]);
product = a(1) * b(1) + a(2) * b(2);

intval2lean_write_product(path, a, b, product, 'ExternalProduct');
end
