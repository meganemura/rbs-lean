class EnumProbe
  def run(order)
    order.update_columns("status" => "unmapped")
    order.status.upcase
  end
end
