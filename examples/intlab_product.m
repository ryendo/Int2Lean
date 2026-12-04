function intlab_product(path)
% Run from the repository root with INTLAB initialized or Octave interval loaded.
% addpath('interop/intlab', 'examples'); intlab_product('product.toml')
a = infsup([1, -1], [2, 1]);
b = infsup([2; 3], [2; 3]);
product = a(1) * b(1) + a(2) * b(2);

[fid, message] = fopen(path, 'wt');
if fid == -1, error('%s', message); end
cleanup = onCleanup(@() fclose(fid));
fprintf(fid, 'operation = "mul"\nname = "ExternalProduct"\n[A]\n');
intval2lean_write_value(fid, a);
fprintf(fid, '[B]\n');
intval2lean_write_value(fid, b);
fprintf(fid, '[result]\n');
intval2lean_write_value(fid, product);
end
